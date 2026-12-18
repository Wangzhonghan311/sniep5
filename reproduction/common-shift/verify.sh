#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python verify_algebra.py
(cd solver && node exterior_exact.js)
if [[ "${1:-}" == "--full" ]]; then
  (cd solver && python regression.py)
fi
