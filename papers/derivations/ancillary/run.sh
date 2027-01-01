#!/bin/sh
# Exact checks used in the paper. Python 3.8 or newer with SymPy. About half a minute.
cd "$(dirname "$0")" || exit 1
for f in verify transverse aligned modules; do
  echo "== $f.py"
  "${PYTHON:-python3}" -B "$f.py" || exit 1
done
echo "All checks passed."
