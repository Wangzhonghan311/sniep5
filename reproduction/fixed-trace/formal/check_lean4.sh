#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
python3 -B scan.py
python3 -B align.py
lake --wfail --log-level=warning build
python3 -B audit.py
python3 -B fault.py
lake env lean --run Dependencies.lean
echo 'Criterion and finite bounds audited. Run compare.sh separately.'
