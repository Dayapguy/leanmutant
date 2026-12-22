/-
LeanMutant: `#leanmut T` makes small changes to the statement of the proved
theorem `T` and asks Lean about each changed statement (a "mutant"):

1. Does the original proof still prove it? (The proof is re-read from the
   source and run against the mutant.)
2. If not, does cheap automation prove it?
3. If not, is it false: a small-value counterexample checked by `decide`, or
   a proof of its negation by automation?

This file is not imported. `leanmutant.py` appends it to leanaudit's
`LeanAudit.lean` (whose helpers it uses: `closesBy`, `witnessSearch`,
`cheapImplies`, `withBudget`, `parallelMap`, …) and compiles the two as one
module. `#leanmut T` is placed right after `T` in a copy of `T`'s file, so the
proof is re-elaborated with the same `open`s, namespace and options.

Each change is classified by its direction: a *stronger* mutant implies the
original statement, a *weaker* one is implied by it, an *incomparable* one
neither. Weaker mutants follow from the theorem itself, so they are counted
and skipped.
-/
open Lean Meta Elab Command

namespace LeanMutant
open LeanAudit

/-- A candidate mutant: operator, where it is, the change's own direction
(`+1`: the new piece implies the old one, `-1`: the reverse, `0`: neither), the
polarity of the position (`+1`, `-1`, or `0` when unknown), the new statement,
and for a dropped hypothesis the index of the dropped top-level binder. -/
structure Cand where
  op : String
  site : String
  atomDir : Int
  pol : Int
  expr : Expr
  dropIdx : Option Nat := none
  /-- For a change inside an atom (a number in `n < 5`): closed goals `new → old` and
  `old → new` over the data variables, decided later to find the change's direction. -/
  goals? : Option (Expr × Expr) := none
  deriving Inhabited

def Cand.direction (c : Cand) : String :=
  let d := c.atomDir * c.pol
  if d > 0 then "stronger" else if d < 0 then "weaker" else "incomparable"

def hypLabel (n : Name) (idx : Nat) : String :=
  if n.hasMacroScopes || n.isAnonymous then s!"hyp #{idx + 1}" else s!"hyp {n}"

/-- (old head, new head, class of the new head's instance, label, direction of the change) -/
def relSwaps' : List (Name × Name × Name × String × Int) :=
  [(``LE.le, ``LT.lt, ``LT, "≤→<", 1), (``LT.lt, ``LE.le, ``LE, "<→≤", -1),
   (``GE.ge, ``GT.gt, ``LT, "≥→>", 1), (``GT.gt, ``GE.ge, ``LE, ">→≥", -1)]

/-- Interval swaps (same arguments, different endpoint): neither direction in general. -/
def intervalSwaps : List (Name × Name × String) :=
  [(`Finset.Icc, `Finset.Ico, "Icc→Ico"), (`Finset.Ico, `Finset.Icc, "Ico→Icc"),
   (`Finset.Ioc, `Finset.Ioo, "Ioc→Ioo"), (`Finset.Ioo, `Finset.Ioc, "Ioo→Ioc")]

/-- Swaps that keep the arguments: Boolean `&&` ↔ `||`, `List.any` ↔ `List.all`. -/
def sameArgSwaps : List (Name × Name × String) :=
  [(`and, `or, "&&→||"), (`or, `and, "||→&&"), (`Bool.and, `Bool.or, "&&→||"),
   (`Bool.or, `Bool.and, "||→&&"), (`List.any, `List.all, "any→all"), (`List.all, `List.any, "all→any")]

/-- `∀ x, ∃ y, P x y` → `∃ y, ∀ x, P x y` (stronger), when `y`'s type doesn't depend on `x`. -/
def swapForallExists (n : Name) (t b : Expr) (bi : BinderInfo) : MetaM (Option Expr) := do
  if ← isProp t then return none
  withLocalDecl n bi t fun x => do
    let body := (b.instantiate1 x).consumeMData
    let args := body.getAppArgs
    unless body.isAppOf ``Exists && args.size == 2 do return none
    let .lam m ty inner mbi := args[1]! | return none
    if ty.containsFVar x.fvarId! then return none
    let lvl ← getLevel ty
    withLocalDecl m mbi ty fun y => do
      let p := inner.instantiate1 y
      return some (mkApp2 (mkConst ``Exists [lvl]) ty (← mkLambdaFVars #[y] (← mkForallFVars #[x] p)))

def isInhabited (t : Expr) : MetaM Bool := do
  try
    discard <| synthInstance (← mkAppM ``Nonempty #[t])
    return true
  catch _ => return false

/-- Changes of the node `e` itself (not of its subterms): (operator, direction, new node). -/
def nodeMuts (e : Expr) : MetaM (Array (String × Int × Expr)) := do
  let mut out := #[]
  let args := e.getAppArgs
  let .const c us := e.getAppFn | return out
  for (old, new, cls, label, d) in relSwaps' do
    if c == old && args.size == 4 then
      try
        let inst ← synthInstance (mkApp (mkConst cls us) args[0]!)
        out := out.push (label, d, mkAppN (mkConst new us) #[args[0]!, inst, args[2]!, args[3]!])
      catch _ => pure ()
  if c == ``And && args.size == 2 then out := out.push ("∧→∨", -1, mkAppN (mkConst ``Or) args)
  if c == ``Or && args.size == 2 then out := out.push ("∨→∧", 1, mkAppN (mkConst ``And) args)
  if c == ``Eq && args.size == 3 && !args[0]!.isSort then out := out.push ("=→≠", 0, mkNot e)
  if c == ``Ne && args.size == 3 then out := out.push ("≠→=", 0, mkAppN (mkConst ``Eq us) args)
  if c == ``OfNat.ofNat && args.size == 3 then
    if let .lit (.natVal k) := args[1]! then
      for (label, k') in [("n→n+1", k + 1), ("n→n-1", k - 1)] do
        if label == "n→n-1" && k == 0 then continue
        try
          let n' := mkRawNatLit k'
          let inst ← synthInstance (mkApp2 (mkConst ``OfNat us) args[0]! n')
          out := out.push (label, 0, mkApp3 (mkConst ``OfNat.ofNat us) args[0]! n' inst)
        catch _ => pure ()
  if c == ``Exists && args.size == 2 then
    if let .lam n t b bi := args[1]! then
      -- `∀ x, P x` implies `∃ x, P x` when the type is inhabited
      out := out.push ("∃→∀", if ← isInhabited t then 1 else 0, .forallE n t b bi)
  if c == `Finset.range && args.size == 1 then
    try out := out.push ("range n→range (n+1)", 0, mkApp (e.getAppFn) (← mkAdd args[0]! (mkNatLit 1)))
    catch _ => pure ()
  for (old, new, label) in intervalSwaps do
    if c == old && args.size == 5 && (← getEnv).contains new then
      out := out.push (label, 0, mkAppN (mkConst new us) args)
  -- same-signature swaps whose direction is decided at the enclosing atom
  for (old, new, label) in sameArgSwaps do
    if c == old && (← getEnv).contains new then
      out := out.push (label, 0, mkAppN (mkConst new us) args)
  -- `a ≤ b` → `a = b` (stronger)
  if (c == ``LE.le || c == ``GE.ge) && args.size == 4 then
    try out := out.push (if c == ``LE.le then "≤→=" else "≥→=", 1, ← mkEq args[2]! args[3]!)
    catch _ => pure ()
  return out

/-- `new → old` and `old → new` under everything in scope: the variables and the
hypotheses that come before the atom, so a change is compared where it sits. -/
def atomGoals (old new : Expr) : MetaM (Option (Expr × Expr)) := do
  let xs := (← getLCtx).getFVars
  let g1 ← mkForallFVars xs (← mkArrow new old)
  let g2 ← mkForallFVars xs (← mkArrow old new)
  if g1.hasFVar || g2.hasFVar then return none
  return some (g1, g2)

/-- Tactics that compare an old and a new atom. -/
def atomTactics : List String := ["decide", "intros; omega", "intros; linarith", "intros; simp_all",
  -- monotonicity: `a ≤ c` from `b ≤ c` and `a ≤ b` (and the `<` and right-hand variants),
  -- the side goal closed by `gcongr` (Mathlib only; unparsable without it)
  "intros; rename_i h; first | exact le_trans (by gcongr <;> norm_num) h | exact lt_of_le_of_lt (by gcongr <;> norm_num) h | exact le_trans h (by gcongr <;> norm_num) | exact lt_of_lt_of_le h (by gcongr <;> norm_num)"]

def provesCheaply (goal : Expr) : MetaM Bool := do
  for src in atomTactics do
    if let some tac ← parseTactic? s!"({src})" then
      if ← closesBy goal tac (tacticHeartbeats / 4) then return true
  return false

/-- Decide the direction of a change inside an atom: `none` if the new atom is
equivalent to the old one (the mutant changes nothing). -/
def resolve (c : Cand) : MetaM (Option Cand) := do
  let some (g1, g2) := c.goals? | return some c
  let s ← provesCheaply g1
  let w ← provesCheaply g2
  if s && w then return none
  -- without variables, `new → old` holds whenever `old` is true: that is no direction
  -- (`sqrt 2 = 1` is not stronger than `sqrt 1 = 1`)
  let closed ← forallTelescope g1 fun xs _ => do
    let some new := xs.back? | return false
    return !(← inferType new).hasFVar
  return some { c with goals? := none, atomDir := if closed then 0 else if s then 1 else if w then -1 else 0 }

/-- Polarity of the explicit arguments under head constant `c`, at polarity `pol`. -/
def argPolarity (c : Name) (pol : Int) : Int :=
  if c == ``Not then -pol
  else if c == ``And || c == ``Or || c == ``Exists then pol
  else 0

/-- Every single-site change inside `e`, which sits at polarity `pol`. Binders are
opened with local variables, so every subterm handed to `nodeMuts` is closed up to
those variables. -/
partial def walk (e : Expr) (pol : Int) (site : String) : MetaM (Array Cand) := do
  let mut out : Array Cand := (← nodeMuts e).map fun (op, d, e') =>
    { op, site, atomDir := d, pol, expr := e' }
  match e with
  | .mdata m b =>
    for c in ← walk b pol site do out := out.push { c with expr := .mdata m c.expr }
  | .forallE n t b bi =>
    if ← isProp t then
      for c in ← walk t (-pol) site do out := out.push { c with expr := .forallE n c.expr b bi }
    let inner ← withLocalDecl n bi t fun x => do
      (← walk (b.instantiate1 x) pol site).mapM fun c => return { c with expr := ← mkForallFVars #[x] c.expr }
    out := out ++ inner
    if let some e' ← (try swapForallExists n t b bi catch _ => pure none) then
      out := out.push { op := "∀∃→∃∀", site, atomDir := 1, pol, expr := e' }
    -- `∀ x, P x` → `∃ x, P x` for a data variable inside the statement
    unless ← isProp t do
      if ← isProp (mkForall n bi t b) then
        try
          let lvl ← getLevel t
          out := out.push { op := "∀→∃", site, atomDir := if ← isInhabited t then -1 else 0, pol,
                            expr := mkApp2 (mkConst ``Exists [lvl]) t (.lam n t b bi) }
        catch _ => pure ()
  | .lam n t b bi =>
    let inner ← withLocalDecl n bi t fun x => do
      (← walk (b.instantiate1 x) pol site).mapM fun c => return { c with expr := ← mkLambdaFVars #[x] c.expr }
    out := out ++ inner
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``OfNat.ofNat then return out
    let finfo ← try some <$> getFunInfoNArgs fn args.size catch _ => pure none
    let p := match fn with
      | .const c _ => argPolarity c pol
      | _ => 0
    -- `e` is an atom at a known polarity whose arguments are not: a change inside it
    -- gets its direction from comparing the old and new atom (`atomGoals`)
    let atom := p == 0 && pol != 0 && (← isProp e)
    for i in [0:args.size] do
      -- implicit and instance arguments are types and instances: leave them alone
      if let some fi := finfo then
        if let some pi := fi.paramInfo[i]? then
          unless pi.binderInfo.isExplicit do continue
      for c in ← walk args[i]! p site do
        let e' := mkAppN fn (args.set! i c.expr)
        if atom && c.pol == 0 && c.goals?.isNone then
          out := out.push { c with expr := e', pol, goals? := ← atomGoals e e' }
        else
          out := out.push { c with expr := e' }
  | _ => pure ()
  return out

/-- The top-level binders: hypotheses get their own site; the conclusion is at
positive polarity and can also be replaced by `False`. -/
partial def walkTop (e : Expr) (idx : Nat := 0) : MetaM (Array Cand) := do
  match e with
  | .mdata m b => return (← walkTop b idx).map fun c => { c with expr := .mdata m c.expr }
  | .forallE n t b bi =>
    let mut out := #[]
    if ← isProp t then
      for c in ← walk t (-1) (hypLabel n idx) do out := out.push { c with expr := .forallE n c.expr b bi }
    let inner ← withLocalDecl n bi t fun x => do
      (← walkTop (b.instantiate1 x) (idx + 1)).mapM fun c => return { c with expr := ← mkForallFVars #[x] c.expr }
    if let some e' ← (try swapForallExists n t b bi catch _ => pure none) then
      out := out.push { op := "∀∃→∃∀", site := "conclusion", atomDir := 1, pol := 1, expr := e' }
    return out ++ inner
  | _ =>
    let base ← walk e 1 "conclusion"
    if e.isConstOf ``False then return base
    return #[{ op := "conclusion→False", site := "conclusion", atomDir := 1, pol := 1, expr := mkConst ``False }] ++ base

/-- Drop one top-level hypothesis that nothing later depends on. -/
def dropHyps (ty : Expr) : MetaM (Array Cand) :=
  forallTelescope ty fun xs concl => do
    let mut out := #[]
    for i in [0:xs.size] do
      let x := xs[i]!
      let ld ← x.fvarId!.getDecl
      unless ← isProp ld.type do continue
      let used ← (xs.extract (i+1) xs.size).anyM fun y => return (← inferType y).containsFVar x.fvarId!
      if used || concl.containsFVar x.fvarId! then continue
      out := out.push { op := "drop hypothesis", site := hypLabel ld.userName i, atomDir := 1, pol := 1,
                        expr := ← mkForallFVars (xs.toList.eraseIdx i).toArray concl, dropIdx := some i }
    return out

/-- At most this many mutants per theorem besides dropped hypotheses and `conclusion→False`. -/
def maxOther : Nat := /-MAX_OTHER-/14

structure Mutant where
  id : Nat
  cand : Cand

/-- The mutants of `ty`, in a deterministic order (so `#leanmut_declare` can name them
by id): every dropped hypothesis and `conclusion→False`, then the other operators taken
in turn (round robin), up to `maxOther`. Ill-typed mutants are removed and weaker ones
counted. -/
def mutantsOf (ty : Expr) : MetaM (Array Mutant × Nat × Nat × Nat) := do
  let all := (← dropHyps ty) ++ (← walkTop ty)
  let mut ok : Array Cand := #[]
  let mut illTyped := 0
  let mut weaker := 0
  let mut equivalent := 0
  for c in all do
    if c.expr == ty then continue
    unless (← isTypeCorrect c.expr) && (← isProp c.expr) do illTyped := illTyped + 1; continue
    if c.goals?.isNone && c.direction == "weaker" then weaker := weaker + 1; continue
    ok := ok.push c
  let always := ok.filter fun c => c.op == "drop hypothesis" || c.op == "conclusion→False"
  let rest := ok.filter fun c => !(c.op == "drop hypothesis" || c.op == "conclusion→False")
  -- round robin over operators, in order of first appearance; a change inside an atom
  -- has its direction decided only when its turn comes
  let mut ops : Array String := #[]
  for c in rest do
    unless ops.contains c.op do ops := ops.push c.op
  let groups := ops.map fun o => rest.filter (·.op == o)
  let mut next := groups.map fun _ => 0
  let mut picked : Array Cand := #[]
  while picked.size < maxOther && (List.range groups.size).any (fun g => next[g]! < groups[g]!.size) do
    for g in [0:groups.size] do
      if picked.size ≥ maxOther then break
      -- the group's next candidate that is not weaker or equivalent
      let mut found := false
      while !found && next[g]! < groups[g]!.size do
        let c := groups[g]![next[g]!]!
        next := next.set! g (next[g]! + 1)
        match ← resolve c with
        | none => equivalent := equivalent + 1
        | some c =>
          if c.direction == "weaker" then weaker := weaker + 1
          else picked := picked.push c; found := true
  let chosen := always ++ picked
  return ((List.range chosen.size).toArray.zip chosen |>.map fun (i, c) => { id := i, cand := c },
    illTyped, weaker, equivalent)

/-! ### Re-running the original proof -/

/-- Names bound by the declaration signature's binders, in order (`none` for `_`
and anonymous instance binders). -/
def sigBinders (cmd : Syntax) : Array (Option Name) :=
  match cmd.find? (·.getKind == ``Lean.Parser.Command.declSig) with
  | none => #[]
  | some sig => sig[0].getArgs.foldl (init := #[]) fun acc b =>
      let k := b.getKind
      if k == ``Lean.Parser.Term.explicitBinder || k == ``Lean.Parser.Term.implicitBinder ||
          k == ``Lean.Parser.Term.strictImplicitBinder then
        acc ++ b[1].getArgs.map fun i => if i.isIdent then some i.getId
          else if i[0].isIdent then some i[0].getId else none
      else if k == ``Lean.Parser.Term.instBinder then
        acc.push (if b[1].getNumArgs > 0 && b[1][0].isIdent then some b[1][0].getId else none)
      else if b.isIdent then acc.push (some b.getId)
      else acc.push none

/-- The proof: the term after `:=`, if the declaration is `theorem … := term` (no
`where`, no equation-style definition). -/
def proofTerm (cmd : Syntax) : Except String Syntax := do
  let some v := cmd.find? (·.getKind == ``Lean.Parser.Command.declValSimple)
    | throw "not a `:= proof` declaration (equations or no value)"
  if v.getNumArgs > 3 && !v[3].isMissing && v[3].getNumArgs > 0 then throw "has a `where` clause"
  return v[1]

/-- Top-level binder names of a type. -/
partial def topBinders (e : Expr) (acc : Array Name := #[]) : Array Name :=
  match e.consumeMData with
  | .forallE n _ b _ => topBinders b (acc.push n)
  | _ => acc

/-- How the original proof is re-run: the source proof and the names of the binders
the signature introduces (section variables and auto-bound implicits first). -/
structure Replay where
  proof : Syntax
  names : Array Name

/-- Read the declaration of `n` back from the current file and parse it. -/
def replayOf (n : Name) (ty : Expr) : CommandElabM (Except String Replay) := do
  let some ranges ← findDeclarationRanges? n | return .error "no source range"
  let fm ← getFileMap
  let a := (fm.ofPosition ranges.range.pos).byteIdx
  let b := (fm.ofPosition ranges.range.endPos).byteIdx
  let some src := String.fromUTF8? (fm.source.toUTF8.extract a b) | return .error "bad source range"
  let cmd ← match Parser.runParserCategory (← getEnv) `command src with
    | .ok s => pure s
    | .error e => return .error s!"cannot re-parse the declaration: {e}"
  let proof ← match proofTerm cmd with
    | .ok p => pure p
    | .error e => return .error e
  let sig := sigBinders cmd
  let tys := topBinders ty
  -- binders before the signature's own: section variables and auto-bound implicits
  let mut extra := 0
  match (List.range sig.size).find? (fun i => sig[i]!.isSome) with
  | some i =>
    let nm := sig[i]!.get!
    match (List.range tys.size).find? (fun j => tys[j]!.eraseMacroScopes == nm) with
    | some j => if j ≥ i then extra := j - i else return .error "signature binders not found in the type"
    | none => return .error "signature binders not found in the type"
  | none => pure ()
  let nSig := extra + sig.size
  if nSig > tys.size then return .error "more signature binders than the type has"
  return .ok { proof, names := tys.extract 0 nSig }

/-- The tactic that re-runs the proof on a goal `∀ binders, statement`: introduce the
signature's binders under their own names, then the original tactic block (or `exact`
the original term). -/
def replayTactic (r : Replay) (drop : Option Nat) : TermElabM Syntax := do
  let mut ids : Array (TSyntax `term) := #[]
  for i in [0:r.names.size] do
    if drop == some i then continue
    let n := r.names[i]!
    ids := ids.push (← if n.hasMacroScopes || n.isAnonymous then `(_) else pure ⟨mkIdent n⟩)
  let body ← match r.proof with
    | `(by $seq:tacticSeq) => `(tactic| ($seq))
    | t => `(tactic| exact $(⟨t⟩))
  if ids.isEmpty then return body
  `(tactic| (intro $ids*; $(⟨body⟩)))

/-! ### Judging a mutant -/

/-- Tactics tried when the original proof fails (each after `intros`). -/
def proveBattery : List (String × String) :=
  triviality ++ [("simp_all", "simp_all"), ("linarith", "linarith"), ("nlinarith", "nlinarith"),
    ("norm_num", "norm_num at *")]

/-- Tactics tried on the negation of a mutant. -/
def refuteTactics : List (String × String) :=
  [("decide", "decide"), ("simp", "simp"), ("norm_num", "norm_num"),
   ("grind", "intro h; grind"), ("simp_all", "intro h; simp_all")]

/-- Elaborate each source term (at type `t` if given); skip the ones that fail. Errors are
not recovered from: a proof field whose tactic fails would otherwise become `sorry`, and
`⟨0, 0, 0, sorry⟩ : Line` is a value the type doesn't have. -/
def elabTerms (srcs : List String) (t : Option Expr := none) : MetaM (Array Expr) := do
  let mut out := #[]
  for src in srcs do
    if let .ok stx := Parser.runParserCategory (← getEnv) `term src then
      try
        let e ← Term.TermElabM.run' (Term.withoutErrToSorry do
          let v ← Term.elabTerm stx t
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars v)
        unless e.hasMVar || e.hasSorry || e.hasSyntheticSorry do out := out.push e
      catch _ => pure ()
  return out

/-- `fun k => k == 0`, `fun k => k != 0` (to `Bool`), or `id`, `fun k => k + 1` (to `ℕ`). -/
def simpleNatFunctions (toBool : Bool) : MetaM (Array Expr) :=
  elabTerms (if toBool then ["fun (k : Nat) => k == 0", "fun (k : Nat) => k != 0"]
    else ["fun (k : Nat) => k", "fun (k : Nat) => k + 1"])

/-- ℝ and ℚ (by name: Mathlib may not be loaded). -/
def isField (t : Expr) : Bool := t.isConstOf `Real || t.isConstOf `Rat

/-- Small rationals, most useful first (squares help with `√`). -/
def fieldValueSrcs : List String := ["0", "1", "-1", "2", "1/2", "4", "-2", "3", "-1/2"]

/-- Small values to try for a variable of type `t` (`none`: type not covered). -/
partial def smallValues (t : Expr) : MetaM (Option (Array Expr)) := do
  let t ← instantiateMVars t
  if t.isConstOf ``Nat then return some ((List.range 9).toArray.map mkNatLit)
  if t.isConstOf ``Int then
    return some ((#[0, 1, -1, 2, -2, 3, -3, 4, -4] : Array Int).map toExpr)
  if t.isConstOf ``Bool then return some #[toExpr false, toExpr true]
  if isField t then
    let vs ← elabTerms fieldValueSrcs t
    return if vs.isEmpty then none else some vs
  if t.isProp then return some #[mkConst ``True, mkConst ``False]
  if t.isAppOfArity ``List 1 && t.appArg!.isConstOf ``Nat then
    let ls : List (List Nat) := [[], [0], [1], [2], [0, 0], [0, 1], [1, 0], [1, 1], [2, 1], [1, 2, 3]]
    return some (ls.toArray.map toExpr)
  if t.isAppOfArity ``Option 1 && t.appArg!.isConstOf ``Nat then
    return some #[toExpr (none : Option Nat), toExpr (some 0), toExpr (some 1), toExpr (some 2)]
  if t.isAppOfArity ``Prod 2 && t.appFn!.appArg!.isConstOf ``Nat && t.appArg!.isConstOf ``Nat then
    let ps : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)]
    return some (ps.toArray.map toExpr)
  -- a type variable (universes are set to 0 first): two small finite types
  if t == mkSort levelOne then
    return some ((#[2, 3, 4] : Array Nat).map fun k => mkApp (mkConst ``Fin) (mkNatLit k))
  -- `Fin k` for a known `k`: its first 4 elements (none for `Fin 0`)
  if t.isAppOfArity ``Fin 1 then
    let some k ← evalNat t.appArg! | return none
    return some (← elabTerms ((List.range (min k 4)).map fun j => s!"({j} : Fin {k})") t)
  -- permutations of `Fin k` (Mathlib): identity, a swap, a rotation and its inverse
  let permOf? : Option Expr :=
    if t.isAppOfArity `Equiv.Perm 1 then some t.appArg!
    else if t.isAppOfArity `Equiv 2 && t.appFn!.appArg! == t.appArg! then some t.appArg!
    else none
  if let some fk := permOf? then
    unless fk.isAppOfArity ``Fin 1 do return none
    let some k ← evalNat fk.appArg! | return none
    if k > 4 then return none
    -- below 3 the swap, the rotation and its inverse coincide (or are the identity)
    let srcs := [s!"(1 : Equiv.Perm (Fin {k}))", s!"Equiv.swap (0 : Fin {k}) {k - 1}",
      s!"finRotate {k}", s!"(finRotate {k}).symm"]
    -- from 4 on, also a permutation that is not a cycle: two disjoint swaps
    let srcs := if k == 4 then srcs ++ ["Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2"] else srcs
    let vs ← elabTerms (srcs.take (if k ≤ 1 then 1 else if k == 2 then 2 else 5)) t
    return if vs.isEmpty then none else some vs
  -- finite sets (Mathlib) of a covered type: ∅, {a}, {b}, {a, b}, {a, b, c}
  if t.isAppOfArity `Finset 1 then
    let some vs ← smallValues t.appArg! | return none
    let mk (es : List Expr) : MetaM (Option Expr) := do
      try
        let mut s ← mkAppOptM ``EmptyCollection.emptyCollection #[t, none]
        for e in es do s ← mkAppOptM ``Insert.insert #[t.appArg!, t, none, e, s]
        return some s
      catch _ => return none
    let picks := [[], [0], [1], [0, 1], [0, 1, 2]].filter (·.all (· < vs.size))
    let mut out := #[]
    for pk in picks do
      if let some e ← mk (pk.map (vs[·]!)) then out := out.push e
    return if out.isEmpty then none else some out
  -- pairs of covered types: the first 3 × 3 values
  if t.isAppOfArity ``Prod 2 then
    let some as ← smallValues t.appFn!.appArg! | return none
    let some bs ← smallValues t.appArg! | return none
    let mut out := #[]
    for a in as.extract 0 3 do
      for b in bs.extract 0 3 do
        try out := out.push (← mkAppM ``Prod.mk #[a, b]) catch _ => pure ()
    return some out
  -- functions: constant functions at the codomain's first values, plus a few simple
  -- non-constant ones on ℕ
  if let .forallE n d c bi := t then
    if !c.hasLooseBVars then
      if let some vs ← smallValues c then
        let consts := (vs.extract 0 3).map fun v => Expr.lam n d v bi
        let more ← if d.isConstOf ``Nat && (c.isConstOf ``Bool || c.isConstOf ``Nat) then
            simpleNatFunctions (c.isConstOf ``Bool)
          else if isField d && d == c then
            elabTerms ["fun x => x", "fun x => x + 1", "fun x => 2 * x", "fun x => -x"] t
          else pure #[]
        return some (consts ++ more)
  -- sets (Mathlib): empty, everything, the positives, the negatives, the nonnegatives,
  -- and two singletons
  if t.isAppOfArity `Set 1 then
    let a := t.appArg!
    let num := a.isConstOf ``Nat || a.isConstOf ``Int || isField a
    let srcs := if num then ["∅", "Set.univ", "{x | 0 < x}", "{x | x < 0}", "{x | 0 ≤ x}", "{0}", "{1}"]
      else ["∅", "Set.univ"]
    let vs ← elabTerms srcs t
    return if vs.isEmpty then none else some vs
  -- a structure whose fields are numbers and proofs (`Line`: `a b c : ℝ` and
  -- `a ^ 2 + b ^ 2 ≠ 0`): small numbers, proofs by `decide`/`norm_num`, those that elaborate
  if let some sn := t.constName? then
    let env ← getEnv
    if isStructure env sn && !isClass env sn then
      let kinds? ← forallTelescope (getStructureCtor env sn).type fun xs _ => xs.mapM fun x => do
        let ty ← inferType x
        if ← isProp ty then return some none
        if ty.isConstOf ``Nat then return some (some ["0", "1", "2"])
        if ty.isConstOf ``Int || isField ty then return some (some ["0", "1", "-1"])
        return none
      if kinds?.all Option.isSome then
        let kinds := kinds?.map (·.get!)
        let nNum := (kinds.filter Option.isSome).size
        if 0 < nNum && nNum ≤ 4 then
          -- index tuples, smallest sum first
          let tuples := (List.range (3 ^ nNum)).map (fun i => (List.range nNum).map fun j => i / 3 ^ j % 3)
          let tuples := (tuples.toArray.qsort fun a b => a.sum < b.sum).toList.take 16
          let prf := if (← parseTactic? "norm_num").isSome then "by first | decide | norm_num"
            else "by decide"
          let srcs := tuples.map fun tu => Id.run do
            let mut parts := #[]
            let mut j := 0
            for k in kinds do
              match k with
              | some vals => parts := parts.push vals[tu[j]!]!; j := j + 1
              | none => parts := parts.push prf
            return s!"⟨{", ".intercalate parts.toList}⟩"
          let vs ← elabTerms srcs t
          return if vs.isEmpty then none else some (vs.extract 0 6)
  -- a type defined as another one (`Matrix m n α := m → n → α`, `Set α := α → Prop`):
  -- unfold the head definition once and try again
  if let some t' ← (try unfoldDefinition? t catch _ => pure none) then
    if t' != t then return ← smallValues t'
  return none

/-- Has the theorem's time cap (`#leanmut T within seconds`) run out? -/
def pastDeadline : MetaM Bool := do
  match (← getOptions).find? `leanmut.deadline with
  | some (.ofNat t) => return (← IO.monoMsNow) ≥ t
  | _ => return false

/-- Has the `withBudget` around us, or the theorem's time cap, run out? -/
def overBudget : MetaM Bool := do
  if ← pastDeadline then return true
  match (← getOptions).find? `leanaudit.stopAt with
  | some (.ofNat n) => return (← IO.getNumHeartbeats) ≥ n
  | _ => return false

/-- The summands of `a + b + …`. -/
partial def sumTerms (e : Expr) : Array Expr :=
  if e.isAppOfArity ``HAdd.hAdd 6 then sumTerms e.appFn!.appArg! ++ sumTerms e.appArg! else #[e]

/-- Values the hypotheses pin down: `x = e` (or `e = x`) gives `x := e`;
`∀ ys, f ys = e` gives `f := fun ys => e`; `… + x + … = e` gives
`x := e - (the other summands)`. These are only candidates: every hypothesis is
still checked at the values built from them. -/
def hypDefinitions (data hyps : Array Expr) : MetaM (Array (FVarId × Expr)) := do
  let isData (e : Expr) : Bool := e.isFVar && data.contains e
  let mut out := #[]
  for h in hyps do
    -- every variable the hypothesis can define; the search uses the first one whose
    -- definition mentions only variables that already have values
    let ds ← forallTelescope h fun ys body => do
      let some (_, l, r) := body.eq? | return #[]
      if !ys.isEmpty then
        let f := l.getAppFn
        if isData f && l.getAppArgs == ys && !r.containsFVar f.fvarId! then
          return #[(f.fvarId!, ← mkLambdaFVars ys r)]
        return #[]
      let mut ds := #[]
      for (l, r) in [(l, r), (r, l)] do
        if isData l && !r.containsFVar l.fvarId! then ds := ds.push (l.fvarId!, r)
      for (l, r) in [(l, r), (r, l)] do
        let ts := sumTerms l
        if ts.size < 2 then continue
        for t in ts do
          if isData t && !r.containsFVar t.fvarId!
              && !(ts.any fun u => u != t && u.containsFVar t.fvarId!) && (ts.filter (· == t)).size == 1 then
            let others := ts.filter (· != t)
            try
              let rest ← (others.extract 1 others.size).foldlM mkAdd others[0]!
              ds := ds.push (t.fvarId!, ← mkSub r rest)
            catch _ => pure ()
      return ds
    out := out ++ ds
  return out

/-- Lemmas `norm_num` gets when evaluating at small values (those that exist here),
plus the definitions of the current file that the statement uses. -/
def normTactic (m : Expr) : MetaM (Option Syntax) := do
  let env ← getEnv
  let base := [`Finset.sum_range_succ, `Finset.prod_range_succ, `Fin.sum_univ_succ,
    `Fin.prod_univ_succ, `Matrix.det_fin_two, `Matrix.det_fin_three,
    -- sums over a finite set as a type (`∑ i : Finset.Icc 1 n, …`)
    `Finset.sum_coe_sort, `Finset.sum_attach, `Finset.Icc_ofNat_ofNat].filter env.contains
  let locals := m.getUsedConstants.toList.filter fun c =>
    (env.getModuleIdxFor? c).isNone && !isPrivateName c && !c.isInternal && !isMatcherCore env c &&
      match env.find? c with
      | some (.defnInfo _) => true
      | _ => false
  let names := (base ++ locals).map toString
  parseTactic? s!"norm_num [{", ".intercalate names}]"

/-- Rewrites into decidable form, then `decide`: `IsRelPrime` on ℕ to `Nat.Coprime`, and
membership in intervals and set-builder sets (Mathlib names, those that exist here). -/
def decideRwTactic : MetaM (Option Syntax) := do
  let env ← getEnv
  let rws := [("← ", `Nat.coprime_iff_isRelPrime), ("", `Set.mem_Ici), ("", `Set.mem_Iic),
    ("", `Set.mem_Ioi), ("", `Set.mem_Iio), ("", `Set.mem_Icc), ("", `Set.mem_Ico),
    ("", `Set.mem_Ioc), ("", `Set.mem_Ioo), ("", `Set.mem_setOf_eq), ("", `Set.mem_univ),
    ("", `Set.mem_singleton_iff), ("", `Set.mem_insert_iff)].filter (env.contains ·.2)
  if rws.isEmpty then return none
  parseTactic? s!"(simp only [{", ".intercalate (rws.map fun (d, n) => d ++ toString n)}] <;> decide)"

/-- Facts no decision procedure reaches, by lemma: which small permutations are cycles. -/
def knownTactic : MetaM (Option Syntax) := do
  unless (← getEnv).contains `isCycle_finRotate do return none
  parseTactic? ("(first | exact isCycle_finRotate | exact isCycle_finRotate.inv" ++
    " | exact Equiv.Perm.isCycle_swap (by decide) | exact fun h => Equiv.Perm.IsCycle.ne_one h rfl)")

/-- Tactics that may prove a closed statement with quantifiers inside (a hypothesis such
as `∀ a ∈ S, ∀ b ∈ S, a + b ∈ S` at `S = {x | 0 < x}`), after unfolding set membership.
Those that don't parse here (Mathlib-only) are left out. -/
def proofTactics : MetaM (Array Syntax) := do
  let env ← getEnv
  let lemmas := [`Set.mem_setOf_eq, `Set.mem_univ, `Set.mem_empty_iff_false,
    `Set.mem_singleton_iff, `neg_pos, `neg_neg].filter env.contains
  let pre := if lemmas.isEmpty then "skip"
    else s!"try simp only [{", ".intercalate (lemmas.map toString)}]"
  let srcs := [s!"(({pre}) <;> intros <;> positivity)", s!"(({pre}) <;> intros <;> linarith)",
    s!"(({pre}) <;> grind)",
    s!"(({pre}) <;> (intro x; rcases lt_trichotomy x 0 with h | h | h <;> simp_all <;> linarith))"]
  let mut out := #[]
  for src in srcs do
    if let some t ← parseTactic? src then out := out.push t
  return out

/-- The tactics that evaluate a closed statement besides `decide`. -/
structure Evaluators where
  norm : Option Syntax := none
  decideRw : Option Syntax := none
  known : Option Syntax := none
  proofs : Array Syntax := #[]
  /-- tactic-battery runs left for this search (they are the slowest step) -/
  proofRuns : IO.Ref Nat

def evaluators (m : Expr) : MetaM Evaluators :=
  return { norm := ← normTactic m, decideRw := ← decideRwTactic, known := ← knownTactic,
           proofs := ← proofTactics, proofRuns := ← IO.mkRef 40 }

/-- `decide`, then the rewrites into decidable form, on `p` and on `¬p`. -/
def decideEv (ev : Evaluators) (p : Expr) : MetaM (Option Bool) := do
  if let some b ← decideAt p then return some b
  let some tac := ev.decideRw | return none
  if p.hasFVar || p.hasMVar then return none
  if ← closesBy p tac (tacticHeartbeats / 4) then return some true
  if ← closesBy (mkNot p) tac (tacticHeartbeats / 4) then return some false
  return none

/-- The bound for `k` bounded ℕ quantifiers: about 20 cases each way, at most ~1000 in all. -/
def forallBound (k : Nat) : Nat :=
  if k ≤ 1 then 20 else if k == 2 then 10 else if k == 3 then 6 else 4

def natLt (a : Expr) (bnd : Nat) : Expr :=
  mkApp4 (mkConst ``LT.lt [levelZero]) (mkConst ``Nat) (mkConst ``instLTNat) a (mkNatLit bnd)

/-- `∀ n : ℕ, …` with every ℕ quantifier along the `∀` spine bounded (`∀ n, n < B → …`), so
`decide` can check it. The head is unfolded up to 3 times first (`StrictMonoOn f s`). A false
result is a real counterexample; a true one is not a proof. -/
def boundedForall (p : Expr) : MetaM (Option (Expr × Nat)) := do
  let mut e := p
  for _ in [0:3] do
    if e.isForall then break
    let some e' ← (try unfoldDefinition? e catch _ => pure none) | return none
    e := e'.headBeta
  let rec count : Expr → Nat
    | .forallE _ t b _ => (if t.isConstOf ``Nat then 1 else 0) + count b
    | _ => 0
  let k := count e
  if k == 0 then return none
  let bnd := forallBound k
  let rec go : Expr → Expr
    | .forallE n t b bi =>
      if t.isConstOf ``Nat then
        .forallE n t (.forallE `h (natLt (.bvar 0) bnd) ((go b).liftLooseBVars 0 1) .default) bi
      else .forallE n t (go b) bi
    | e => e
  return some (go e, bnd)

/-- `∃ n : ℕ, …` (nested too) with each `n` bounded, `∃ n, n < 20 ∧ …`. A true result is a
witness, so a real proof; a false one is not. -/
def boundedExists : Expr → Option Expr
  | .app (.app (.const ``Exists us) t) (.lam n t' b bi) =>
    if t.isConstOf ``Nat then
      let b' := (boundedExists b).getD b
      some (mkApp2 (.const ``Exists us) t (.lam n t' (mkAnd (natLt (.bvar 0) 20) b') bi))
    else none
  | _ => none

/-! ### Numerical evaluation

For closed statements about ℝ that no tactic settles at a point (`√` of a non-square,
`circumradius a b c` unfolded, a sum of real powers): evaluate both sides in exact
rationals while possible, else in floating-point intervals widened past the rounding
error, and compare only when the intervals are apart. Lean's conventions are kept:
`x / 0 = 0`, `√x = 0` for `x ≤ 0`, truncated subtraction on ℕ. Not a kernel proof. -/

/-- A number: exact, or an interval known to contain it. -/
inductive NVal where
  | exact (q : Rat)
  | iv (lo hi : Float)

namespace NVal

def ratToFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- An interval widened by more than the error of the operation that made it. -/
def mk (lo hi : Float) (rel : Float := 1e-14) (abs : Float := 1e-300) : Option NVal :=
  if !lo.isFinite || !hi.isFinite || lo > hi then none
  else some (.iv (lo - lo.abs * rel - abs) (hi + hi.abs * rel + abs))

def bounds : NVal → Option (Float × Float)
  | exact q =>
    let f := ratToFloat q
    if f.isFinite then some (f - f.abs * 1e-14 - 1e-300, f + f.abs * 1e-14 + 1e-300) else none
  | iv lo hi => some (lo, hi)

def add : NVal → NVal → Option NVal
  | exact a, exact b => some (exact (a + b))
  | x, y => do let (a, b) ← x.bounds; let (c, d) ← y.bounds; mk (a + c) (b + d)

def neg : NVal → Option NVal
  | exact a => some (exact (-a))
  | iv lo hi => some (iv (-hi) (-lo))

def sub (x y : NVal) : Option NVal := do add x (← neg y)

def mul : NVal → NVal → Option NVal
  | exact a, exact b => some (exact (a * b))
  | exact a, y => if a == 0 then some (exact 0) else mulIv (exact a) y
  | x, exact b => if b == 0 then some (exact 0) else mulIv x (exact b)
  | x, y => mulIv x y
where
  mulIv (x y : NVal) : Option NVal := do
    let (a, b) ← x.bounds; let (c, d) ← y.bounds
    let ps := [a * c, a * d, b * c, b * d]
    mk (ps.foldl min (a * c)) (ps.foldl max (a * c))

/-- `x / y`, with `x / 0 = 0`. -/
def div (x y : NVal) : Option NVal :=
  match x, y with
  | exact a, exact b => some (exact (if b == 0 then 0 else a / b))
  | _, _ => do
    if let exact q := y then if q == 0 then return exact 0
    let (c, d) ← y.bounds
    if c ≤ 0 && 0 ≤ d then none else mul x (← mk (1 / d) (1 / c))

def abs : NVal → Option NVal
  | exact a => some (exact (if a < 0 then -a else a))
  | iv lo hi => if lo ≥ 0 then some (iv lo hi) else if hi ≤ 0 then some (iv (-hi) (-lo))
      else some (iv 0 (max (-lo) hi))

def npow (x : NVal) (k : Nat) : Option NVal := do
  if k > 256 then none
  let x ← if k % 2 == 0 then x.abs else pure x
  let mut r : NVal := exact 1
  for _ in [0:k] do r ← mul r x
  return r

def zpow (x : NVal) (k : Int) : Option NVal := do
  let r ← npow x k.natAbs
  if k ≥ 0 then return r else div (exact 1) r

def sqrt : NVal → Option NVal
  | exact q =>
    if q ≤ 0 then some (exact 0) else
    let n := q.num.toNat
    let s := Nat.sqrt n
    let t := Nat.sqrt q.den
    if s * s == n && t * t == q.den then some (exact ((s : Rat) / (t : Rat))) else do
      let (a, b) ← (exact q).bounds
      mk (Float.sqrt (max a 0)) (Float.sqrt b) 1e-12
  | iv lo hi => if hi ≤ 0 then some (exact 0) else mk (Float.sqrt (max lo 0)) (Float.sqrt hi) 1e-12

def exp (x : NVal) : Option NVal := do
  if let exact q := x then if q == 0 then return exact 1
  let (a, b) ← x.bounds; mk (Float.exp a) (Float.exp b) 1e-12

/-- `Real.log x = log |x|`, `log 0 = 0`. -/
def log (x : NVal) : Option NVal := do
    if let exact q := x then if q == 0 || q == 1 || q == -1 then return exact 0
    let (a, b) ← (← x.abs).bounds
    if a ≤ 0 then none else mk (Float.log a) (Float.log b) 1e-12

def isZero : NVal → Bool
  | exact q => q == 0
  | _ => false

/-- `sin`/`cos` move by at most the width of the interval. -/
def trig (f : Float → Float) (x : NVal) : Option NVal := do
  let (a, b) ← x.bounds
  if b - a > 1e-3 then none
  let m := f ((a + b) / 2)
  mk (m - (b - a) / 2) (m + (b - a) / 2) 1e-12 1e-15

/-- `x ^ y` for real `y`: an integer `y` is `zpow`; else needs `x > 0` (or `x = 0`). -/
def rpow (x y : NVal) : Option NVal := do
  if let exact q := y then
    if q.den == 1 then return ← zpow x q.num
  if let exact q := x then
    if q == 0 then
      let (c, d) ← y.bounds
      return ← if c > 0 || d < 0 then some (exact 0) else none
  let (a, _) ← x.bounds
  if a ≤ 0 then none
  exp (← mul y (← log x))

def lt (x y : NVal) : Option Bool :=
  match x, y with
  | exact a, exact b => some (a < b)
  | _, _ => do
    let (a, b) ← x.bounds; let (c, d) ← y.bounds
    if b < c then some true else if a ≥ d then some false else none

def le (x y : NVal) : Option Bool :=
  match x, y with
  | exact a, exact b => some (a ≤ b)
  | _, _ => do
    let (a, b) ← x.bounds; let (c, d) ← y.bounds
    if b ≤ c then some true else if a > d then some false else none

def eq (x y : NVal) : Option Bool :=
  match x, y with
  | exact a, exact b => some (a == b)
  | _, _ => do
    let (a, b) ← x.bounds; let (c, d) ← y.bounds
    if b < c || d < a then some false else none

end NVal

/-- How a number type computes: ℕ (truncated `-`, floor `/`), ℤ, or a field (ℚ, ℝ). -/
inductive NTy | nat | int | field
  deriving BEq

def nTy? (t : Expr) : Option NTy :=
  let t := t.consumeMData
  if t.isConstOf ``Nat then some .nat else if t.isConstOf ``Int then some .int
  else if t.isConstOf `Real || t.isConstOf ``Rat then some .field else none

def natOf? (v : Option NVal) : Option Nat :=
  match v with
  | some (.exact q) => if q.den == 1 && q.num ≥ 0 then some q.num.toNat else none
  | _ => none

def intOf? (v : Option NVal) : Option Int :=
  match v with
  | some (.exact q) => if q.den == 1 then some q.num else none
  | _ => none

mutual
/-- The value of a closed ℕ, ℤ, ℚ or ℝ term, unfolding definitions as needed. -/
partial def numEval (fuel : Nat) (e : Expr) : MetaM (Option NVal) := do
  if fuel == 0 then return none
  let ev := numEval (fuel - 1)
  let e := e.consumeMData
  if let .lit (.natVal n) := e then return some (.exact n)
  if let .letE _ _ v b _ := e then return ← ev (b.instantiate1 v)
  let e := e.headBeta
  let args := e.getAppArgs
  let some c := e.getAppFn.constName? | return none
  let ev2 (f : NVal → NVal → Option NVal) : MetaM (Option NVal) := do
    let some x ← ev args[4]! | return none
    let some y ← ev args[5]! | return none
    return f x y
  match c, args.size with
  | ``OfNat.ofNat, 3 => ev args[1]!
  | ``OfScientific.ofScientific, 5 =>
    let some m := natOf? (← ev args[2]!) | return none
    let some k := natOf? (← ev args[4]!) | return none
    if k > 30 then return none
    let p : Rat := (10 ^ k : Nat)
    return some (.exact (if args[3]!.isConstOf ``Bool.true then (m : Rat) / p else m * p))
  | ``Nat.cast, 3 | ``NatCast.natCast, 3 | ``Int.cast, 3 | ``IntCast.intCast, 3
  | `Rat.cast, 3 | `RatCast.ratCast, 3 => ev args[2]!
  | ``Int.ofNat, 1 => ev args[0]!
  | ``Int.negSucc, 1 => return (natOf? (← ev args[0]!)).map fun n => .exact (-(n : Rat) - 1)
  | ``HAdd.hAdd, 6 => ev2 NVal.add
  | ``HMul.hMul, 6 => ev2 NVal.mul
  | ``HSub.hSub, 6 =>
    if nTy? args[0]! == some .nat then
      ev2 fun x y => do let d ← NVal.sub x y; if (← NVal.lt d (.exact 0)) then some (.exact 0) else some d
    else ev2 NVal.sub
  | ``HDiv.hDiv, 6 => match nTy? args[0]! with
    | some .field => ev2 NVal.div
    | some .nat => do
      let some a := natOf? (← ev args[4]!) | return none
      let some b := natOf? (← ev args[5]!) | return none
      return some (.exact (a / b : Nat))
    | _ => return none
  | ``HMod.hMod, 6 => do
    unless nTy? args[0]! == some .nat do return none
    let some a := natOf? (← ev args[4]!) | return none
    let some b := natOf? (← ev args[5]!) | return none
    return some (.exact (a % b : Nat))
  | ``HPow.hPow, 6 => do
    let some x ← ev args[4]! | return none
    match nTy? args[1]! with
    | some .nat => return (natOf? (← ev args[5]!)).bind (NVal.npow x)
    | some .int => return (intOf? (← ev args[5]!)).bind (NVal.zpow x)
    | some .field => return (← ev args[5]!).bind (NVal.rpow x)
    | none => return none
  | ``Neg.neg, 3 => return (← ev args[2]!).bind NVal.neg
  | ``Inv.inv, 3 => return (← ev args[2]!).bind (NVal.div (.exact 1))
  | ``Max.max, 4 => do
    let some x ← ev args[2]! | return none
    let some y ← ev args[3]! | return none
    return (NVal.le x y).map fun b => if b then y else x
  | ``Min.min, 4 => do
    let some x ← ev args[2]! | return none
    let some y ← ev args[3]! | return none
    return (NVal.le x y).map fun b => if b then x else y
  | `abs, _ => return (← ev args.back!).bind NVal.abs
  | `Real.sqrt, 1 => return (← ev args[0]!).bind NVal.sqrt
  | `Real.exp, 1 => return (← ev args[0]!).bind NVal.exp
  | `Real.log, 1 => return (← ev args[0]!).bind NVal.log
  | `Real.sin, 1 => return (← ev args[0]!).bind fun x =>
      if NVal.isZero x then some (.exact 0) else NVal.trig Float.sin x
  | `Real.cos, 1 => return (← ev args[0]!).bind fun x =>
      if NVal.isZero x then some (.exact 1) else NVal.trig Float.cos x
  | ``Prod.fst, 3 | ``Prod.snd, 3 =>
    let x := args[2]!.consumeMData
    if x.isAppOfArity ``Prod.mk 4 then ev (if c == ``Prod.fst then x.appFn!.appArg! else x.appArg!)
    else unfold e
  | `Finset.card, 2 => do
    let some xs ← finsetElems args[1]! | return none
    -- distinct elements, compared by their exact values
    let mut seen : Array (List Rat) := #[]
    for x in xs do
      let some k ← key x | return none
      unless seen.contains k do seen := seen.push k
    return some (.exact seen.size)
  | `Real.pi, 0 => return NVal.mk 3.141592653589793 3.141592653589793 1e-15
  | ``Subtype.val, 3 =>
    let x := args[2]!.consumeMData
    if x.isAppOfArity ``Subtype.mk 4 then ev x.appFn!.appArg! else unfold e
  | ``Fin.val, 2 =>
    let x := args[1]!.consumeMData
    if x.isAppOfArity ``Fin.mk 3 then ev x.appFn!.appArg! else unfold e
  | `Finset.sum, 5 | `Finset.prod, 5 => do
    let some xs ← finsetElems args[3]! | return none
    let mut acc : NVal := .exact (if c == `Finset.sum then 0 else 1)
    for x in xs do
      let some v ← ev (mkApp args[4]! x).headBeta | return none
      let some a := (if c == `Finset.sum then NVal.add else NVal.mul) acc v | return none
      acc := a
    return some acc
  | _, _ => unfold e
where
  /-- An element's exact value, componentwise for pairs (`none` if not exact). -/
  key (x : Expr) : MetaM (Option (List Rat)) := do
    let x := x.consumeMData
    if x.isAppOfArity ``Prod.mk 4 then
      let some a ← key x.appFn!.appArg! | return none
      let some b ← key x.appArg! | return none
      return some (a ++ b)
    match ← numEval (fuel - 1) x with
    | some (.exact q) => return some [q]
    | _ => return none
  unfold (e : Expr) : MetaM (Option NVal) := do
    let some e' ← (try unfoldDefinition? e catch _ => pure none) | return none
    numEval (fuel - 1) e'
  /-- The elements of a finite set of numbers, as terms: `range`, intervals, and `univ`
  of `Fin n` or of a finite set seen as a type. -/
  finsetElems (s : Expr) : MetaM (Option (Array Expr)) := do
    let s := s.consumeMData.headBeta
    let args := s.getAppArgs
    let some c := s.getAppFn.constName? | return none
    let elem (t : NTy) (k : Int) : Expr :=
      if t == .nat then mkRawNatLit k.toNat
      else if k ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit k.toNat)
      else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-k - 1).toNat)
    let ints (lo hi : Int) (t : NTy) : Option (Array Expr) :=
      if hi - lo > 500 then none else
      let n : Nat := (hi - lo + 1).toNat
      some ((List.range n).toArray.map fun (i : Nat) => elem t (lo + (i : Int)))
    match c, args.size with
    | `Finset.range, 1 => do
      let some n := natOf? (← numEval (fuel - 1) args[0]!) | return none
      return ints 0 ((n : Int) - 1) .nat
    | `Finset.Icc, 5 | `Finset.Ico, 5 | `Finset.Ioc, 5 | `Finset.Ioo, 5 => do
      let some t := nTy? args[0]! | return none
      if t == .field then return none
      let some lo := intOf? (← numEval (fuel - 1) args[3]!) | return none
      let some hi := intOf? (← numEval (fuel - 1) args[4]!) | return none
      let lo := if c == `Finset.Ioc || c == `Finset.Ioo then lo + 1 else lo
      let hi := if c == `Finset.Ico || c == `Finset.Ioo then hi - 1 else hi
      return ints lo hi t
    | ``EmptyCollection.emptyCollection, 2 => return some #[]
    | ``Singleton.singleton, 4 => return some #[args[3]!]
    | ``Insert.insert, 5 => return (← finsetElems args[4]!).map (#[args[3]!] ++ ·)
    | `Finset.filter, 4 => do
      let some xs ← finsetElems args[3]! | return none
      let mut out := #[]
      for x in xs do
        let some b ← numProp (fuel - 1) (mkApp args[1]! x).headBeta | return none
        if b then out := out.push x
      return some out
    | `Finset.univ, 2 =>
      let t := args[0]!.consumeMData
      if t.isAppOfArity ``Fin 1 then
        let some n := natOf? (← numEval (fuel - 1) t.appArg!) | return none
        return (ints 0 ((n : Int) - 1) .nat).map (·.map fun k =>
          mkApp3 (mkConst ``Fin.mk) t.appArg! k (mkConst ``True.intro))
      if t.isAppOfArity ``Subtype 2 then
        let .lam _ _ body _ := t.appArg!.consumeMData | return none
        let mem := body.consumeMData
        unless mem.isAppOf ``Membership.mem do return none
        let ma := mem.getAppArgs
        -- the set is the argument that is not the bound variable
        let some inner := ma.extract (ma.size - 2) ma.size |>.find? (!·.hasLooseBVars) | return none
        let some xs ← finsetElems inner | return none
        return some (xs.map fun x =>
          mkApp4 (mkConst ``Subtype.mk [levelOne]) t.appFn!.appArg! t.appArg! x (mkConst ``True.intro))
      return none
    | _, _ => return none

/-- Truth value of a closed statement about ℕ, ℤ, ℚ or ℝ by `numEval`. -/
partial def numProp (fuel : Nat) (p : Expr) : MetaM (Option Bool) := do
  if fuel == 0 then return none
  let p := p.consumeMData
  if let .forallE _ a b _ := p then
    if b.hasLooseBVars then return none
    let va ← numProp (fuel - 1) a
    if va == some false then return some true
    let vb ← numProp (fuel - 1) b
    if vb == some true then return some true
    if va == some true then return vb
    return none
  let args := p.getAppArgs
  let num (t : Expr) (x y : Expr) (f : NVal → NVal → Option Bool) : MetaM (Option Bool) := do
    if (nTy? t).isNone then return none
    let some a ← numEval 64 x | return none
    let some b ← numEval 64 y | return none
    return f a b
  let some c := p.getAppFn.constName? | return none
  match c, args.size with
  | ``True, 0 => return some true
  | ``False, 0 => return some false
  | ``Not, 1 => return (← numProp (fuel - 1) args[0]!).map (!·)
  | ``And, 2 => do
    let a ← numProp (fuel - 1) args[0]!
    if a == some false then return some false
    let b ← numProp (fuel - 1) args[1]!
    if b == some false then return some false
    return if a == some true && b == some true then some true else none
  | ``Or, 2 => do
    let a ← numProp (fuel - 1) args[0]!
    if a == some true then return some true
    let b ← numProp (fuel - 1) args[1]!
    if b == some true then return some true
    return if a == some false && b == some false then some false else none
  | ``Iff, 2 => do
    let some a ← numProp (fuel - 1) args[0]! | return none
    let some b ← numProp (fuel - 1) args[1]! | return none
    return some (a == b)
  | ``LT.lt, 4 => num args[0]! args[2]! args[3]! NVal.lt
  | ``LE.le, 4 => num args[0]! args[2]! args[3]! NVal.le
  | ``GT.gt, 4 => num args[0]! args[3]! args[2]! NVal.lt
  | ``GE.ge, 4 => num args[0]! args[3]! args[2]! NVal.le
  | ``Eq, 3 => num args[0]! args[1]! args[2]! NVal.eq
  | ``Ne, 3 => return (← num args[0]! args[1]! args[2]! NVal.eq).map (!·)
  | _, _ =>
    if let some p' ← (try unfoldDefinition? p catch _ => pure none) then
      return ← numProp (fuel - 1) p'
    -- `x ∈ {y | q y}`: through the membership instance to `q x`
    let p' ← (try withTransparency .instances (whnf p) catch _ => pure p)
    if p' == p then return none
    numProp (fuel - 1) p'

end -- mutual

/-- Truth value of a closed statement: `decide` (also after rewriting into decidable form),
known facts by lemma (`IsCycle`), then `norm_num`, each on it and on its negation and all
kernel-checked; then numerical evaluation; last, a `∀` or `∃` over ℕ checked up to a
bound. The level says what decided: 0 `decide` (or a bounded check that is a proof: a `∀`
found false, an `∃` found true), 1 `norm_num`, 2 a bounded check that is not a proof,
3 numerical evaluation (reliable, but not a kernel proof), 4 a tactic proof.

Inside a statement, connectives are evaluated by their parts and quantifiers by small
instances: `∃ x, q x` is true if some `q v` is, `∀ x, q x` false if some `q v` is false;
`S = T` and `S ⊆ T` on sets are read as `∀ x`. Then, for what is still open, a few tactics
(`positivity`, `linarith`, `grind`) on it and on its negation. -/
partial def evalAt (ev : Evaluators) (p : Expr) (depth : Nat := 0) : MetaM (Option Bool × Nat) := do
  if let some b ← decideEv ev p then return (some b, 0)
  if p.hasFVar || p.hasMVar then return (none, 0)
  if let some tac := ev.known then
    if ← closesBy p tac (tacticHeartbeats / 8) then return (some true, 0)
    if ← closesBy (mkNot p) tac (tacticHeartbeats / 8) then return (some false, 0)
  -- a hypothesis that defined the value holds by construction (`∀ n, f n = 3 * n`)
  if let some tac ← parseTactic? "(intros; rfl)" then
    if ← closesBy p tac (tacticHeartbeats / 8) then return (some true, 0)
  if let some tac := ev.norm then
    if ← closesBy p tac (tacticHeartbeats / 4) then return (some true, 1)
    if ← closesBy (mkNot p) tac (tacticHeartbeats / 4) then return (some false, 1)
  if let some b ← numProp 32 p then return (some b, 3)
  if depth < 3 then
    if let some r ← byParts p then return r
  -- tactics, for statements with a quantifier inside (`∀ a ∈ S, ∀ b ∈ S, a + b ∈ S`)
  if (p.find? fun e => e.isForall || e.isLambda).isSome then
    for tac in ev.proofs do
      if (← ev.proofRuns.get) == 0 then break
      ev.proofRuns.modify (· - 1)
      if ← closesBy p tac (tacticHeartbeats / 8) then return (some true, 4)
      if ← closesBy (mkNot p) tac (tacticHeartbeats / 8) then return (some false, 4)
  if let some (q, _) ← boundedForall p then
    if let some b ← decideEv ev q then return (some b, if b then 2 else 0)
  if let some q := boundedExists p then
    if let some b ← decideEv ev q then return (some b, if b then 0 else 2)
  return (none, 0)
where
  /-- By the parts of `p` (connectives, quantifiers over small values, set equality). -/
  byParts (p : Expr) : MetaM (Option (Option Bool × Nat)) := do
    let sub (q : Expr) := evalAt ev q (depth + 1)
    let p := p.consumeMData
    if let .forallE _ t b _ := p then
      if ← isProp t then
        if b.hasLooseBVars then return none
        let (va, la) ← sub t
        if va == some false then return some (some true, la)
        let (vb, lb) ← sub b
        if vb == some true then return some (some true, lb)
        if va == some true && vb == some false then return some (some false, max la lb)
        return none
      -- `∀ x, q x` is false where one instance is
      let some vs ← smallValues t | return none
      for v in vs.extract 0 6 do
        let (vb, lb) ← sub (b.instantiate1 v)
        if vb == some false then return some (some false, lb)
      return none
    let args := p.getAppArgs
    let some c := p.getAppFn.constName? | return none
    match c, args.size with
    | ``Exists, 2 =>
      let .lam _ t b _ := args[1]!.consumeMData | return none
      let some vs ← smallValues t | return none
      for v in vs.extract 0 6 do
        let (vb, lb) ← sub (b.instantiate1 v)
        if vb == some true then return some (some true, lb)
      return none
    | ``Not, 1 => do
      let (v, l) ← sub args[0]!
      return v.map fun b => (some !b, l)
    | ``And, 2 => do
      let (va, la) ← sub args[0]!
      if va == some false then return some (some false, la)
      let (vb, lb) ← sub args[1]!
      if vb == some false then return some (some false, lb)
      if va == some true && vb == some true then return some (some true, max la lb)
      return none
    | ``Or, 2 => do
      let (va, la) ← sub args[0]!
      if va == some true then return some (some true, la)
      let (vb, lb) ← sub args[1]!
      if vb == some true then return some (some true, lb)
      if va == some false && vb == some false then return some (some false, max la lb)
      return none
    | ``Iff, 2 => do
      let (some a, la) ← sub args[0]! | return none
      let (some b, lb) ← sub args[1]! | return none
      return some (some (a == b), max la lb)
    | ``Eq, 3 | ``HasSubset.Subset, 4 | ``HasSSubset.SSubset, 4 => do
      -- sets: `S = T` as `∀ x, x ∈ S ↔ x ∈ T`, `S ⊆ T` as `∀ x, x ∈ S → x ∈ T`
      let t ← whnfR (← inferType args[args.size - 1]!)
      unless t.isAppOfArity `Set 1 do return none
      let (sl, sr) := (args[args.size - 2]!, args[args.size - 1]!)
      let q ← try
          withLocalDeclD `x t.appArg! fun x => do
            let ms ← mkAppM ``Membership.mem #[sl, x]
            let mt ← mkAppM ``Membership.mem #[sr, x]
            let sub' ← mkForallFVars #[x] (← mkArrow ms mt)
            match c with
            | ``Eq => mkForallFVars #[x] (mkIff ms mt)
            | ``HasSubset.Subset => pure sub'
            | _ =>
              let sup ← mkForallFVars #[x] (← mkArrow mt ms)
              pure (mkAnd sub' (mkNot sup))
        catch _ => return none
      let (v, l) ← sub q
      return v.map fun b => (some b, l)
    | _, _ => return none

/-- What the small-value search saw when it found no counterexample. -/
structure SearchStats where
  /-- assignments of the variables tried -/
  assignments : Nat := 0
  /-- of these, where some hypothesis was decided false -/
  hypsFalse : Nat := 0
  /-- where every hypothesis was decided true -/
  hypsMet : Nat := 0
  /-- of these, where the conclusion was decided true too -/
  held : Nat := 0
  /-- why the search stopped before its end, or "" -/
  stopped : String := ""
  deriving ToJson

/-- `¬∃ x, p x` as `∀ x, ¬p x` and `¬(a ∧ b)` as `a → ¬b` at the end of a statement, so the
search can assign `x` and test `a`. Both are equivalences: a counterexample to the result is
one to the original. -/
partial def openNegations (e : Expr) : MetaM Expr :=
  forallTelescope e fun xs c => do
    let some p := c.app1? ``Not | return e
    if let some (_, .lam n t b _) := p.app2? ``Exists then
      return ← mkForallFVars xs (← openNegations (.forallE n t (mkNot b) .default))
    if let some (a, b) := p.app2? ``And then
      return ← mkForallFVars xs (← openNegations (.forallE `h a (mkNot b) .default))
    return e

/-- The natural-number literals in an expression. -/
partial def natLits (e : Expr) (acc : Array Nat := #[]) : Array Nat :=
  match e with
  | .lit (.natVal n) => if acc.contains n then acc else acc.push n
  | .app f a => natLits a (natLits f acc)
  | .lam _ t b _ | .forallE _ t b _ => natLits b (natLits t acc)
  | .letE _ t v b _ => natLits b (natLits v (natLits t acc))
  | .mdata _ b | .proj _ _ b => natLits b acc
  | _ => acc

/-- Values next to the statement's own numbers (`9, 10, 11` for a `10` in it), beyond the
usual small values: the boundary where `d < 10` and `d < 11` part ways. -/
def boundaryValues (m t : Expr) : Array Expr :=
  let isNat := t.isConstOf ``Nat
  if !isNat && !t.isConstOf ``Int then #[] else
  let lo := if isNat then 9 else 5
  let ns := (natLits m).filter (fun n => 8 ≤ n && n ≤ 1000) |>.qsort (· < ·)
  let ks := ns.foldl (fun acc n => [n - 1, n, n + 1].foldl
    (fun acc k => if k ≥ lo && !acc.contains k then acc.push k else acc) acc) #[]
  (ks.extract 0 9).map fun k => if isNat then mkNatLit k else toExpr (k : Int)

/-- A counterexample at small values, checked by `decide` or `norm_num` (Mathlib):
values for every variable (ℕ, ℤ, ℚ, ℝ, Bool, Prop, lists, options, `Fin k`, permutations
of `Fin k`, finite sets, pairs, simple functions; a type variable becomes `Fin 2` or
`Fin 3`) such that every hypothesis evaluates to true and the conclusion to false.
Variables are assigned in order, so a later type can depend on an earlier value
(`i : Fin n`); instance arguments are synthesized for the values chosen. -/
def smallCounterexample (m0 : Expr) : MetaM (Option (String × String) × SearchStats) := do
  let ps := (collectLevelParams {} m0).params.toList
  let m ← openNegations (m0.instantiateLevelParams ps (ps.map fun _ => levelZero))
  let stop (why : String) : MetaM (Option (String × String) × SearchStats) :=
    return (none, { stopped := why })
  forallTelescope m fun xs concl => do
    let mut data := #[]
    let mut hyps := #[]
    let isInst (x : Expr) : MetaM Bool := return (← x.fvarId!.getDecl).binderInfo.isInstImplicit
    -- instance arguments, even `Prop`-valued ones (`[NeZero n]`), get a value: an instance
    for x in xs do
      let t ← inferType x
      if (← isProp t) && !(← isInst x) then hyps := hyps.push t else data := data.push x
    let free ← data.filterM fun x => return !(← isInst x)
    if free.isEmpty then return ← stop "no variables"
    if free.size > 6 then return ← stop "more than 6 variables"
    -- a hypothesis that mentions another hypothesis can't be decided on its own
    if hyps.any (fun h => h.hasAnyFVar fun f => xs.any (fun x => x.fvarId! == f) && !data.any (·.fvarId! == f)) then
      return ← stop "a hypothesis about a hypothesis"
    let ev ← evaluators m
    -- with a real or rational variable fewer assignments: each check may need `norm_num`
    let fieldVar ← free.anyM fun x => return isField (← instantiateMVars (← inferType x))
    let cap := if fieldVar then 300 else 600
    let defs ← hypDefinitions data hyps
    -- a variable that a hypothesis defines from later ones (`n = a ^ 2 + b ^ 2` with `n`
    -- first) moves after them, unless another variable's type mentions it
    for (v, e) in defs do
      let some i := data.findIdx? (·.fvarId! == v) | continue
      let some j := (List.range data.size).reverse.find? (fun k => e.containsFVar data[k]!.fvarId!)
        | continue
      if j ≤ i then continue
      if ← data.anyM (fun y => return (← inferType y).containsFVar v) then continue
      let x := data[i]!
      let (pre, post) := (data.toList.filter (· != x)).splitAt j
      data := (pre ++ [x] ++ post).toArray
    -- each value carries its index in its list; assignments are tried smallest index
    -- sum first, so every variable gets small values before any gets large ones
    let mut cache : Array (Expr × Option (Array Expr)) := #[]
    -- a type without small values only cuts its branch (`Perm (Fin 5)` at `n = 5`)
    let mut noValues : Option Expr := none
    let mut partials : Array (Array Expr × Nat) := #[(#[], 0)]
    for x in data do
      let inst ← isInst x
      let mut next := #[]
      for (a, sum) in partials do
        if next.size ≥ 20000 then break
        let pre := data.extract 0 a.size
        let t ← instantiateMVars ((← inferType x).replaceFVars pre a)
        if inst then
          -- an instance Lean can't find for a literal (`NeZero 3`) is often `⟨by decide⟩`
          let i? ← match ← (try synthInstance? t catch _ => pure none) with
            | some i => pure (some i)
            | none => pure (← elabTerms ["⟨by decide⟩"] t)[0]?
          if let some i := i? then next := next.push (a.push i, sum)
          continue
        -- a value a hypothesis defines from the earlier ones
        if let some (_, e) := defs.find? fun (v, e) =>
            v == x.fvarId! && !e.hasAnyFVar (fun f => !pre.any (·.fvarId! == f)) then
          next := next.push (a.push (← instantiateMVars (e.replaceFVars pre a)).headBeta, sum)
          continue
        let vs? ← match cache.find? (·.1 == t) with
          | some (_, vs?) => pure vs?
          | none => do
            let vs? := (← smallValues t).map (· ++ boundaryValues m t)
            cache := cache.push (t, vs?)
            pure vs?
        let some vs := vs? | noValues := some t; continue
        for i in [0:vs.size] do
          if sum + i ≤ 16 then next := next.push (a.push vs[i]!, sum + i)
      partials := next
    if partials.isEmpty then
      match noValues with
      | some t => return ← stop s!"no small values of {← pp t}"
      | none => return ← stop "no values"
    let tries := ((partials.qsort (·.2 < ·.2)).extract 0 cap).map (·.1)
    let mut tried := 0
    let mut decided := 0
    let mut st : SearchStats := {}
    for a in tries do
      if ← overBudget then return (none, { st with stopped := "budget" })
      -- nothing settles after 30 tries: the statement is out of reach
      if tried ≥ 30 && decided == 0 then return (none, { st with stopped := "nothing decided" })
      st := { st with assignments := st.assignments + 1 }
      let mut ok := true
      let mut hypLevels : Array Nat := #[]
      for h in hyps do
        tried := tried + 1
        let (v, l) ← evalAt ev (h.replaceFVars data a)
        if v.isSome then decided := decided + 1
        hypLevels := hypLevels.push l
        -- a hypothesis only seen false by a bounded check is not shown false
        if v == some false && l != 2 then st := { st with hypsFalse := st.hypsFalse + 1 }
        if v != some true then ok := false; break
      unless ok do continue
      st := { st with hypsMet := st.hypsMet + 1 }
      tried := tried + 1
      let (v, l) ← evalAt ev (concl.replaceFVars data a)
      if v.isSome then decided := decided + 1
      if v == some true && l != 2 then st := { st with held := st.held + 1 }
      if v == some false then
        let mut parts := #[]
        for (x, val) in data.zip a do
          unless ← isInst x do
            parts := parts.push s!"{(← x.fvarId!.getUserName).eraseMacroScopes} = {← pp val}"
        let levels := hypLevels.push l
        let how :=
          if levels.contains 2 then "decide, with a `∀ n : ℕ` hypothesis checked only for small n (not a proof)"
          else if levels.contains 3 then "numerical evaluation (interval arithmetic, not a kernel proof)"
          else if levels.contains 4 then "decide/norm_num, and tactic proofs at the point"
          else if levels.contains 1 then "norm_num" else "decide"
        return (some (", ".intercalate parts.toList, how), st)
    return (none, st)

structure MutResult where
  id : Nat
  op : String
  site : String
  direction : String
  statement : String
  /-- proved-by-original-proof | proved-by-automation |
  refuted-by-decide | refuted-by-bounded-check | refuted-numerically | refuted-by-automation |
  unknown | error -/
  result : String
  method : String := ""
  counterexample : Option String := none
  /-- for a mutant the small-value search did not refute -/
  search : Option SearchStats := none
  ms : Nat := 0
  deriving ToJson

/-- Tactics that may derive an original hypothesis from the changed ones. -/
def deriveTactics : List String := ["assumption", "positivity", "omega", "linarith"]

/-- For a changed hypothesis: `apply` the theorem itself, then derive each of its
hypotheses from those in context (the changed one may still imply the original, or the
others may imply it). Kernel-checked like the rest. -/
def impliedTactic (thm : Name) : MetaM (Option Syntax) := do
  let alts ← deriveTactics.filterM fun t => return (← parseTactic? t).isSome
  if alts.isEmpty then return none
  parseTactic? s!"(intros; apply @{thm} <;> first | {" | ".intercalate alts})"

/-- Tactics for a changed conclusion once the original conclusion is a hypothesis. -/
def fromOriginalBattery : List (String × String) :=
  [("omega", "omega"), ("linarith", "linarith"), ("nlinarith", "nlinarith"),
   ("simp_all", "simp_all"), ("simp_all [Finset.sum_range_succ]", "simp_all [Finset.sum_range_succ]"),
   ("grind", "grind")]

/-- `∀ xs, C xs → C' xs`, where `C' xs` is the mutant's conclusion and `C xs` the theorem
applied to the same variables (it must type-check: same hypotheses). Proving it proves the
mutant, since the theorem gives `C xs`. -/
def fromOriginalGoal (thm : Name) (mutant : Expr) : MetaM (Option Expr) := do
  let ci ← getConstInfo thm
  forallTelescope mutant fun xs mc => do
    let app := mkAppN (mkConst thm (ci.levelParams.map Level.param)) xs
    unless ← (try isTypeCorrect app catch _ => pure false) do return none
    let c ← inferType app
    return some (← mkForallFVars xs (← mkArrow c mc))

def judge (thm : Name) (replay? : Option Replay) (replayHb : Nat) (m : Mutant) :
    TermElabM MutResult := do
  let t0 ← IO.monoMsNow
  let c := m.cand
  let base : MutResult := { id := m.id, op := c.op, site := c.site, direction := c.direction,
                            statement := truncate (← pp c.expr) 2000, result := "unknown" }
  let fin (r : MutResult) : TermElabM MutResult := do return { r with ms := (← IO.monoMsNow) - t0 }
  -- each stage is bounded by heartbeats; the time cap is looked at between them
  let capped := fin { base with method := "not finished: time cap" }
  if ← pastDeadline then return ← capped
  if let some r := replay? then
    let tac ← replayTactic r c.dropIdx
    if ← closesBy c.expr tac replayHb then
      return ← fin { base with result := "proved-by-original-proof" }
  if ← pastDeadline then return ← capped
  if c.site.startsWith "hyp" then
    if let some tac ← impliedTactic thm then
      if ← withBudget (closesBy c.expr tac (tacticHeartbeats / 2)) then
        let method := "implied: the other hypotheses give the original one"
        return ← fin { base with result := "proved-by-automation", method }
  if let some t ← withBudget (tryAutomationWith proveBattery c.expr) then
    return ← fin { base with result := "proved-by-automation", method := t }
  if ← pastDeadline then return ← capped
  let (cex, stats) ← withBudget (smallCounterexample c.expr)
  if let some (at_, how) := cex then
    let result := if how.startsWith "decide, with" then "refuted-by-bounded-check"
      else if how.startsWith "numerical" then "refuted-numerically" else "refuted-by-decide"
    return ← fin { base with result, method := how, counterexample := some at_ }
  let base := { base with search := some stats }
  if ← pastDeadline then return ← fin { base with method := "not finished: time cap" }
  let refuted ← withBudget do
    for (name, src) in refuteTactics do
      if let some tac ← parseTactic? s!"({src})" then
        if ← closesBy (mkNot c.expr) tac then return some name
    return none
  if let some t := refuted then
    return ← fin { base with result := "refuted-by-automation", method := t }
  -- still open: a changed conclusion may follow from the original one
  if c.site == "conclusion" then
    if let some g ← fromOriginalGoal thm c.expr then
      if let some t ← withBudget (tryAutomationWith fromOriginalBattery g) then
        return ← fin { base with result := "proved-by-automation",
                                 method := s!"from the original conclusion, by {t}" }
  fin base

/-- The declaration in this file that `id` means here. A plain lookup can land on an imported
theorem instead: in `namespace Nat`, after `protected theorem add_comm`, `add_comm` is the
general one. -/
def declaredHere (id : Syntax) : CommandElabM Name := do
  let env ← getEnv
  let here (n : Name) := env.contains n && (env.getModuleIdxFor? n).isNone
  let full := (← getCurrNamespace) ++ id.getId
  if here full then return full
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  unless here n do throwError "{id.getId} means {n} here, which is not declared in this file"
  return n

/-- `#leanmut_audit T`: leanaudit's statement checks on the same `T` as `#leanmut T`. -/
syntax (name := leanmutAuditCmd) "#leanmut_audit " ident : command

@[command_elab leanmutAuditCmd] def elabLeanMutAudit : CommandElab := fun stx => do
  let r ← LeanAudit.audit (← declaredHere stx[1])
  IO.println s!"LEANAUDIT_JSON {(toJson r).compress}"

/-- Heartbeats (thousands) for a re-run of the proof under a time cap: a proof that fails on a
mutant often fails slowly. -/
def cappedReplayHeartbeats : Nat := 200000

/-- `#leanmut T`, `#leanmut T heartbeats`, `#leanmut T within seconds`: mutate `T` and print
one `LEANMUT_JSON {…}` line. -/
syntax (name := leanmutCmd) "#leanmut " ident (ppSpace num)? (&" within " num)? : command

@[command_elab leanmutCmd] def elabLeanMut : CommandElab := fun stx => do
  let t0 ← IO.monoMsNow
  let n ← declaredHere stx[1]
  let some ci := (← getEnv).find? n | throwError "unknown {n}"
  let ty := ci.type
  let optHb := maxHeartbeats.get (← getOptions)
  let replayHb := match stx[2].getOptional? with
    | some h => h.isNatLit?.getD optHb
    | none => optHb
  let cap := if stx[3].getNumArgs == 2 then stx[3][1].isNatLit? else none
  let replayHb := match cap with
    | some _ => if replayHb == 0 then cappedReplayHeartbeats else min replayHb cappedReplayHeartbeats
    | none => replayHb
  let withCap {α : Type} (x : TermElabM α) : TermElabM α := match cap with
    | some secs => withOptions (·.insert `leanmut.deadline (.ofNat (t0 + secs * 1000))) x
    | none => x
  let replayE ← replayOf n ty
  -- control: the replay must prove the unchanged statement, or it is not used
  let (replay?, control) ← match replayE with
    | .error e => pure (none, s!"unsupported: {e}")
    | .ok r => do
      let tac ← liftTermElabM <| replayTactic r none
      if ← liftTermElabM (closesBy ty tac replayHb) then pure (some r, "ok")
      else pure (none, "failed: the re-run proof does not prove the unchanged statement")
  let (muts, illTyped, weaker, equivalent) ← liftTermElabM <| withBudget (factor := 40) (mutantsOf ty)
  let results ← liftTermElabM <| withCap <| parallelMap muts (judge n replay? replayHb)
    (fun m e => { id := m.id, op := m.cand.op, site := m.cand.site, direction := m.cand.direction,
                  statement := "", result := "error", method := truncate e 300 })
  let hyps ← liftTermElabM <| forallTelescope ty fun xs _ => do
    let mut out := #[]
    for i in [0:xs.size] do
      let ld ← xs[i]!.fvarId!.getDecl
      if ← isProp ld.type then
        out := out.push (Json.mkObj [("name", toJson (hypName ld.userName)),
          ("site", toJson (hypLabel ld.userName i)), ("type", toJson (truncate (← pp ld.type) 300))])
    return out
  let j := Json.mkObj [
    ("theorem", toJson n.toString),
    ("line", toJson ((← findDeclarationRanges? n).map (·.range.pos.line) |>.getD 0)),
    ("statement", toJson (truncate (← liftTermElabM (pp ty)) 2000)),
    ("replay", toJson control),
    ("usesSorry", toJson ((← collectAxioms n).contains ``sorryAx)),
    ("replayHeartbeats", toJson replayHb),
    ("hypotheses", Json.arr hyps),
    ("illTyped", toJson illTyped), ("weakerSkipped", toJson weaker),
    ("equivalentSkipped", toJson equivalent),
    ("mutants", toJson results),
    ("ms", toJson ((← IO.monoMsNow) - t0))]
  IO.println s!"LEANMUT_JSON {j.compress}"
where
  hypName (n : Name) : String :=
    if n.hasMacroScopes then toString n.eraseMacroScopes ++ "✝" else toString n

/-- `#leanmut_check T`: is the statement of `T` itself false at small values? For statements
with no proof yet (`sorry`), where there is nothing to mutate against. Prints one
`LEANMUT_CHECK {…}` line. -/
syntax (name := leanmutCheckCmd) "#leanmut_check " ident : command

@[command_elab leanmutCheckCmd] def elabLeanMutCheck : CommandElab := fun stx => do
  let t0 ← IO.monoMsNow
  let n ← declaredHere stx[1]
  let some ci := (← getEnv).find? n | throwError "unknown {n}"
  let (cex, stats) ← liftTermElabM <| withBudget (factor := 20) (smallCounterexample ci.type)
  -- a statement without variables has nothing to search: try to prove its negation
  let refuted ← liftTermElabM <| withBudget do
    if cex.isSome then return none
    for (name, src) in refuteTactics do
      if let some tac ← parseTactic? s!"({src})" then
        if ← closesBy (mkNot ci.type) tac then return some name
    return none
  let cex := cex.orElse fun _ => refuted.map fun t => ("the negation is proved", t)
  let j := Json.mkObj [
    ("theorem", toJson n.toString),
    ("counterexample", toJson (cex.map (·.1))),
    ("method", toJson (cex.map (·.2))),
    ("search", toJson stats),
    ("ms", toJson ((← IO.monoMsNow) - t0))]
  IO.println s!"LEANMUT_CHECK {j.compress}"

/-- `#leanmut_declare T i j …`: add mutants `i j …` of `T` as `sorry` theorems
`T._mut<i>`, for random testing (`#leanaudit_random`) in a separate process. -/
syntax (name := leanmutDeclareCmd) "#leanmut_declare " ident (ppSpace num)* : command

@[command_elab leanmutDeclareCmd] def elabLeanMutDeclare : CommandElab := fun stx => do
  let n ← declaredHere stx[1]
  let some ci := (← getEnv).find? n | throwError "unknown {n}"
  let ids := stx[2].getArgs.filterMap (·.isNatLit?)
  let (muts, _, _, _) ← liftTermElabM <| withBudget (factor := 40) (mutantsOf ci.type)
  for m in muts do
    unless ids.contains m.id do continue
    try
      let value ← liftTermElabM <| mkSorry m.cand.expr false
      liftCoreM <| addDecl (.thmDecl { name := n.str s!"_mut{m.id}", levelParams := ci.levelParams,
                                         type := m.cand.expr, value })
    catch _ => pure ()

end LeanMutant
