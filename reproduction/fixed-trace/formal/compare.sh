#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if [[ $(uname) == Darwin && ${TRUST_LOCAL_SOURCE:-0} == 1 ]]; then
  exec lake comparator --inadvisably-no-sandbox --json
fi
exec lake comparator --json
