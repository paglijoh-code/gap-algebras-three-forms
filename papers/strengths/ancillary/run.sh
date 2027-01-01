#!/usr/bin/env bash
# Runs every exact calculation of the paper. Needs Python 3 with numpy, sympy and python-flint.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
for s in eighth_moment section rank factor tangent_identities tangent_rank seven_readings denominators control; do
  echo "== $s"; "${PYTHON:-python3}" -B "$s.py"
done
echo "all calculations passed"
