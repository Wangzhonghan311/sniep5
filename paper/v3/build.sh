#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ! -f interact.cls ]]; then
  curl -fsSL https://raw.githubusercontent.com/rstudio/rticles/42eef1450f623658deb1ccecd1e4608c80af3730/inst/rmarkdown/templates/tf/skeleton/interact.cls -o interact.cls
fi
python3 - <<'PY'
import hashlib, pathlib
if hashlib.sha256(pathlib.Path("interact.cls").read_bytes()).hexdigest() != "99f0a10a170c42cb222ea4984eac4bc7d6a0099f2199276d377efce2625c7102":
    raise SystemExit("Expected the pinned Interact class v1.05")
PY
tectonic --keep-logs "$@" Manuscript.tex
