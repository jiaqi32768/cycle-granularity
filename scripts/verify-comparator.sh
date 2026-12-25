#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for tool in bwrap lake lean python3; do command -v "$tool" >/dev/null || { echo "Missing $tool" >&2; exit 1; }; done
prefix=$(lean --print-prefix)
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
from pathlib import Path
import json,sys
cfg=json.loads(Path("comparator.json").read_text())
assert "external_kernels" not in cfg and not cfg.get("definition_names")
prefix=Path(sys.argv[2])
cfg["external_kernels"]={"nanoda":[str(prefix/"bin/nanoda_bin")],"con-ron":[str(prefix/"bin/con-ron")]}
Path(sys.argv[1]).write_text(json.dumps(cfg))
PY
lake exe cache get
lake comparator --config "$config"
