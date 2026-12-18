#!/usr/bin/env bash
# One command that checks everything and regenerates all diagrams and figures.
#   1. builds the Lean library
#   2. fails if any Lean file contains `sorry` or `admit`
#   3. exports declarations and audits axioms (only propext, Classical.choice, Quot.sound)
#   4. regenerates theorem networks (docs/<Topic>/network.md, network_<Step>.png)
#   5. regenerates formula figures (docs/<Topic>/figures/)
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== 1. lake build"
lake build

echo "== 2. sorry / admit scan"
if grep -rnwE 'sorry|admit' --include='*.lean' StormwaterLean StormwaterLean.lean; then
  echo "FAIL: found sorry/admit above"; exit 1
fi
echo "none found"

echo "== 3. export + axiom audit"
lake env lean --run scripts/Export.lean build/decls.json

echo "== 4. theorem networks"
python3 scripts/network.py build/decls.json

echo "== 5. figures"
for f in scripts/plots/*.py; do
  case "$(basename "$f")" in style.py) continue;; esac
  topic=$(basename "$f" .py)
  case "$topic" in nrcs) dir=NRCS;; tc) dir=TimeOfConcentration;; uh) dir=UnitHydrograph;; storage) dir=StageStorage;; outlets) dir=Outlets;; routing) dir=Routing;; *) dir=$topic;; esac
  python3 "$f" "docs/$dir/figures"
done
echo "All checks passed."
