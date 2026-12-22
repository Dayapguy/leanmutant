#!/bin/bash
# leanmutant on real library code: ~900 Mathlib lemmas about ℕ (binomials, factorials,
# enumerative combinatorics, logarithms, square roots, gcd, intervals).
# Expects a VM set up by leanpaper/bench/setup.sh (Mathlib v4.34 in ~/gp), and ~/leanaudit
# and ~/leanmutant copied over. Writes ~/out/mathlib-report.md and ~/out/mathlib.json.
set -e
source ~/.elan/env
M=~/gp/.lake/packages/mathlib/Mathlib
rm -rf ~/gp/ml && mkdir -p ~/gp/ml ~/out
# copies with unique names: leanmutant's work files are named after the file
for f in $(cd $M && find Data/Nat/Choose Data/Nat/Factorial Combinatorics/Enumerative Data/Nat/GCD -name '*.lean') \
         Data/Nat/Log.lean Data/Nat/Sqrt.lean Order/Interval/Finset/Nat.lean; do
  cp $M/$f ~/gp/ml/$(echo ${f%.lean} | tr / _).lean
done
cd ~/gp
start=$(date +%s)
PYTHONIOENCODING=utf-8 python3 ~/leanmutant/leanmutant.py ml/*.lean --project ~/gp --leanaudit ~/leanaudit \
  --jobs ${JOBS:-2} --theorem-timeout ${CAP:-60} --timeout ${TIMEOUT:-14000} --no-random -v \
  --json ~/out/mathlib.json --out ~/out/mathlib-report.md > ~/out/mathlib.log 2>&1 || true
echo "elapsed $(( $(date +%s) - start ))s" >> ~/out/mathlib.log
echo ALL_DONE >> ~/out/mathlib.log
