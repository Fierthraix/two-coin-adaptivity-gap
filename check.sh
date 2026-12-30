#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p work
export SHARP_BUILD="$(mktemp -d "$PWD/work/check.XXXXXXXX")"
bash lean.sh --version
while read -r mod; do
  echo "Checking $mod"
  bash lean.sh -o "$SHARP_BUILD/$mod.olean" "$mod.lean"
done < <(awk '/^import / {print $2}' Audit.lean)
bash lean.sh Audit.lean | LC_ALL=C sort > "$SHARP_BUILD/axioms.txt"
python3 audit.py "$SHARP_BUILD/axioms.txt"
bash lean.sh Replay.lean
echo "Checked files under $SHARP_BUILD"
