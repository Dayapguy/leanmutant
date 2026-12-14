#!/bin/bash
# Milestone 2 on a fresh Ubuntu VM: the 6 PutnamBench solutions (humanfia-lab's preview, written
# by a GPT-5.5 agent) that build on Lean/Mathlib v4.34. The dataset has no license, so the files
# are downloaded here and never committed. Expects ~/leanpaper/bench/setup.sh (for the Mathlib
# project ~/gp), ~/leanaudit/{LeanAudit.lean,leanaudit.py} and ~/leanmutant/ copied over.
# Writes ~/out/putnam-report.md and ~/out/putnam.json.
set -e
[ -d ~/gp/.lake ] || bash ~/leanpaper/bench/setup.sh
source ~/.elan/env
mkdir -p ~/gp/Putnam ~/out
BASE=https://huggingface.co/datasets/humanfia-lab/putnambench-solution-preview/resolve/main/Putnam-bench-verified
FILES=""
for f in 1962/Putnam1962A5 1962/Putnam1962A6 1962/Putnam1962B2 1962/Putnam1962B3 1962/Putnam1962B5 1963/Putnam1963A2; do
  n=$(basename $f)
  [ -f ~/gp/Putnam/$n.lean ] || curl -sSfL -o ~/gp/Putnam/$n.lean $BASE/$f.lean
  FILES="$FILES Putnam/$n.lean"
done
cd ~/gp
start=$(date +%s)
PYTHONIOENCODING=utf-8 python3 ~/leanmutant/leanmutant.py $FILES --project ~/gp --leanaudit ~/leanaudit \
  --jobs ${JOBS:-2} --timeout ${TIMEOUT:-5400} --json ~/out/putnam.json --out ~/out/putnam-report.md -v \
  > ~/out/putnam.log 2>&1 || true
echo "elapsed $(( $(date +%s) - start ))s" >> ~/out/putnam.log
echo ALL_DONE >> ~/out/putnam.log
