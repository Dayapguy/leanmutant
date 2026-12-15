#!/bin/bash
# The Mathlib toy theorems (bench/MathlibToy.lean) on the Mathlib project ~/gp.
# Expects ~/leanpaper/bench/setup.sh, ~/leanaudit/ and ~/leanmutant/ copied over.
# Writes ~/out/toy-report.md and ~/out/toy.json.
set -e
[ -d ~/gp/.lake ] || bash ~/leanpaper/bench/setup.sh
source ~/.elan/env
mkdir -p ~/gp/Toy ~/out
cp ~/leanmutant/bench/MathlibToy.lean ~/gp/Toy/MathlibToy.lean
cd ~/gp
PYTHONIOENCODING=utf-8 python3 ~/leanmutant/leanmutant.py Toy/MathlibToy.lean --project ~/gp --leanaudit ~/leanaudit \
  --jobs 2 --json ~/out/toy.json --out ~/out/toy-report.md -v > ~/out/toy.log 2>&1 || true
echo ALL_DONE >> ~/out/toy.log
