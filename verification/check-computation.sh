#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
for test in computation/E02/verify_hardness.py computation/E02/verify_solvers.py \
  computation/E03/verify_placement.py computation/E03/verify_refinement.py \
  computation/E03/verify_triplets.py computation/E03/verify_triplet_hardness.py
do
  python3 -B "$test"
done
python3 -B computation/E03/mixed_triplets.py --self-test
expected=$(mktemp)
trap 'rm -f "$expected"' EXIT
python3 -B computation/refinement_table.py > "$expected"
cmp "$expected" manuscript/sections/refinement-table.tex
echo "PASS: published resolution table agrees with the enumerated scores."
