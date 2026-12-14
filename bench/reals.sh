#!/bin/bash
# The real-number toy theorems (bench/RealsToy.lean) on the Mathlib project ~/gp.
# Expects ~/leanpaper/bench/setup.sh, ~/leanaudit/ and ~/leanmutant/ copied over.
# Writes ~/out/reals-report.md and ~/out/reals.json.
set -e
[ -d ~/gp/.lake ] || bash ~/leanpaper/bench/setup.sh
source ~/.elan/env
mkdir -p ~/gp/Toy ~/out
cp ~/leanmutant/bench/RealsToy.lean ~/gp/Toy/RealsToy.lean
cd ~/gp
PYTHONIOENCODING=utf-8 python3 ~/leanmutant/leanmutant.py Toy/RealsToy.lean --project ~/gp --leanaudit ~/leanaudit \
  --jobs 2 --json ~/out/reals.json --out ~/out/reals-report.md -v > ~/out/reals.log 2>&1 || true
echo ALL_DONE >> ~/out/reals.log
