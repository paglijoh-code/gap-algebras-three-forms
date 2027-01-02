#!/usr/bin/env bash
# Runs every exact calculation of the paper. Needs Python 3 with numpy, sympy and python-flint.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
for s in lowclass actions redundant minimal classfour laws; do
  echo "== $s"
  "${PYTHON:-python3}" -B "$s.py"
done
echo "all calculations passed"
