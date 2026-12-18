#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build Challenge Solution
python3 audit.py
