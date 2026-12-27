"""Replay Lean output to test original source locations without a Lean installation."""
import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

import leanmutant


class DeclarationLines(unittest.TestCase):
    def replay(self, declarations, names, wanted=None):
        with tempfile.TemporaryDirectory() as d:
            project = Path(d)
            source = project / "Main.lean"
            source.write_text("".join(f"theorem {n} : True := by trivial\n" for n in declarations),
                              encoding="utf-8")
            output = "".join("LEANMUT_JSON " + json.dumps({"theorem": n, "line": 99}) + "\n"
                             for n in names)
            la = SimpleNamespace(lean_argv=lambda *args: [], run=lambda *args: SimpleNamespace(stdout=output))
            rec = leanmutant.run_file(la, project, source, wanted, {}, 10, False, False)
            return [t["line"] for t in rec["theorems"]]

    def test_first_matching_declaration(self):
        declarations = ["x", "A.x", "x", "B.y", "y", "A.B.y", "C.z", "z"]
        names = ["A.x", "x", "A.B.y", "C.z", "_private.Main.0.D.x", "prefixx", "missing"]
        self.assertEqual(self.replay(declarations, names), [1, 1, 4, 7, 1, 99, 99])

    def test_filtered_declarations(self):
        self.assertEqual(self.replay(["A.x", "x"], ["A.x"], {"Other.x"}), [2])

    def test_deep_namespace(self):
        prefix = "Long." * 10000
        self.assertEqual(self.replay(["A.x", "x"], [prefix + "A.x", prefix + "xx"]), [1, 99])
