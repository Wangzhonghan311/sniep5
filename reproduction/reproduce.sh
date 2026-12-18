#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1
unset PYTHONOPTIMIZE
case "${1:-paired}" in
  paired) python3 -I -B crosscheck.py ;;
  common) (cd common-shift && bash verify.sh --full) ;;
  fixed) (cd fixed-trace/solver
    for check in audit jets translated quotient verify regress boundary; do
      echo "== $check =="
      python3 -B -u "$check.py"
    done
    python3 -B -u check_certificate.py certificates/*.json) ;;
  reference) (cd fixed-trace && cmp solver/raw98.py reference/raw98.py &&
    cd reference && python3 -B -u compare.py) ;;
  scan) (cd fixed-trace/formal && python3 -B scan.py && python3 -B align.py) ;;
  lean) for dir in common-shift/lean4 fixed-trace/formal; do
      (cd "$dir" && bash check_lean4.sh)
    done ;;
  *) echo "Use paired | common | fixed | reference | scan | lean" >&2; exit 2 ;;
esac
