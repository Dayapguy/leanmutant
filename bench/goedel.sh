#!/bin/bash
# Milestone 1 on a fresh Ubuntu VM: the 8 Goedel-Prover-V3 files that compile (leanpaper's bench).
# Expects ~/leanpaper/bench/{setup.sh,rebuild.py}, ~/leanaudit/{LeanAudit.lean,leanaudit.py}
# and ~/leanmutant/ copied over. Writes ~/out/goedel-report.md and ~/out/goedel.json.
set -e
[ -d ~/gp/.lake ] || bash ~/leanpaper/bench/setup.sh
source ~/.elan/env
[ -f ~/gp/attempts.json ] || ~/venv/bin/python ~/leanpaper/bench/rebuild.py ~/val.parquet ~/gp/GP
mkdir -p ~/out
cd ~/gp
FILES=""
for row in 15 16 28 29 36 51 62 73; do FILES="$FILES GP/A$row.lean"; done
start=$(date +%s)
PYTHONIOENCODING=utf-8 python3 ~/leanmutant/leanmutant.py $FILES --project ~/gp --leanaudit ~/leanaudit \
  --jobs ${JOBS:-2} --timeout ${TIMEOUT:-5400} --json ~/out/goedel.json --out ~/out/goedel-report.md -v \
  > ~/out/goedel.log 2>&1 || true
echo "elapsed $(( $(date +%s) - start ))s" >> ~/out/goedel.log
echo ALL_DONE >> ~/out/goedel.log
