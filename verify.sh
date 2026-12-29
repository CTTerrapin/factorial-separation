#!/usr/bin/env bash
# From an unpacked copy, run: bash verify.sh
set -euo pipefail
cd "$(dirname "$0")"
python3 review/check_files.py
lean --version
lake --version
# Fetch dependencies at the revisions in lake-manifest.json.
# Each line of this file is a module identifier.
imports=()
while IFS= read -r line; do imports+=("$line"); done < review/mathlib-imports.txt
lake exe cache get "${imports[@]}"
lake env python3 review/rebuild.py --jobs "${JOBS:-2}"
lake env lean -j1 Audit.lean
lake env lean -j1 --run review/Replay.lean --inspect
lake env bash review/check_exports.sh
