#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p work
export SHARP_BUILD="$(mktemp -d "$PWD/work/check.XXXXXXXX")"
bash lean.sh --version
for mod in Tape TapeBox TapeDelete Chart Rotation PacketSigns Realize Score Transverse Dyadic Comparison
do
  echo "Checking $mod"
  bash lean.sh -o "$SHARP_BUILD/$mod.olean" "$mod.lean"
done
bash lean.sh Audit.lean > "$SHARP_BUILD/axioms.txt"
python3 audit.py "$SHARP_BUILD/axioms.txt"
echo "Checked files under $SHARP_BUILD"
