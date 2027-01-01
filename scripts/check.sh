#!/usr/bin/env bash
# Any error fails the check. The final message is printed only if every Lean check succeeds.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
# The default linker deployment target of Lean 4.19 produces binaries that fail to start on recent macOS.
export MACOSX_DEPLOYMENT_TARGET="${MACOSX_DEPLOYMENT_TARGET:-13.0}"
if ! command -v lake >/dev/null; then
  printf '%s\n' 'Lake not found. Install Lean using elan.' >&2
  exit 127
fi
printf '%s\n' 'Checking the toolchain and dependencies'
lake --version
if [[ ! -f lake-manifest.json ]]; then
  lake update
fi
# If dependencies or the cache are missing, restore them from the existing manifest instead of re-resolving pinned versions.
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
printf '%s\n' 'Building all proofs and the three examples'
lake build GeneralConic Examples
lake env lean tests/Issues.lean
lake env lean tests/Regression.lean
printf '%s\n' 'Auditing the axioms used by all project modules and examples'
lake env lean tests/Audit.lean
printf '%s\n' 'Lean build, examples, counterexamples, regression tests and axiom audit passed'
