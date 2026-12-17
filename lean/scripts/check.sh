#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Frozen statement SHA-256 lock ==="
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS

echo "=== 2. Static hygiene scan (CatalanTranscendence/ + PrintAxioms.lean) ==="
if grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|debug\.skipKernelTC|csimp)\b' CatalanTranscendence/ PrintAxioms.lean; then
  echo "FAIL: banned token found" >&2
  exit 1
fi
if grep -rnE '\baxiom\b' CatalanTranscendence/ PrintAxioms.lean; then
  echo "FAIL: custom axiom word found" >&2
  exit 1
fi
if grep -rnE '^import Mathlib$' CatalanTranscendence/ comparator/ PrintAxioms.lean; then
  echo "FAIL: bare import Mathlib found" >&2
  exit 1
fi
echo "HYGIENE_OK: 0 banned tokens, 0 custom axiom words, 0 bare import Mathlib"

echo "=== 3. Full Lean build ==="
lake build CatalanTranscendence

echo "=== 4. Public #print axioms probe (26 theorems) ==="
lake env lean PrintAxioms.lean

echo "=== CHECK PASSED ==="
