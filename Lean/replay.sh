#!/bin/sh
# Run with a configured Lean project (4.36.0 + pinned Mathlib).
# Usage: sh Lean/replay.sh /path/to/prepared/project [all|lean]
mode=${2:-all}
case "$mode" in lean|all) ;; *) echo "Choose all or lean"; exit 2 ;; esac
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
proj=$(CDPATH='' cd "${1:-.}" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/q8-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cd "$proj"
lake env lean --version
lake env lean --version | grep -q '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' || { echo "Lean build mismatch"; exit 2; }
rev=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
grep -q "$rev" lake-manifest.json || { echo "Mathlib pin not found in project manifest"; exit 2; }
echo "Mathlib manifest revision: $rev"
export PATH="$(lake env printenv PATH)"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
cd "$tmp"
compile_group () {
  for m in "$@"; do
    echo "Strict compile: $m"
    cp "$here/$m.lean" .
    if command -v shasum >/dev/null; then shasum -a 256 "$m.lean"; else sha256sum "$m.lean"; fi
    lean -j2 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  done
}
replay_group () {
  audit="$1"
  compile_group "$audit"
  set -- $(awk '/^#print axioms /{print $3}' "$audit.lean")
  test "$#" -eq 291
  if [ "$mode" = lean ]; then
    echo "PASS: strict Lean compilation only ($# audited names)"
    return
  fi
  echo "Exporting $# names and their dependencies"
  leanexport "$audit" -- "$@" > proofs.jsonl
  test -s proofs.jsonl
  echo "Export length in bytes: $(wc -c < proofs.jsonl)"
  echo "Replaying in a fresh Lean kernel"
  leanchecker --from-export proofs.jsonl
  echo "Independent replay with Nanoda"
  nanoda_bin "$here/$audit.json" < proofs.jsonl
  echo "PASS: $audit"
}
compile_group Absorb Layer BoxCost ShiftSupport Coeff DyadicPrimes Expansion Flags Split Gram Triangle LatticeBase LatticeWidth LatticeSize LatticeDet LatticeGram LatticeScalar Secant Pivot Pencil PrimeAverage PrimeWeight Assembly Reindex Centered Good Incidence Grid LatticeReduce NoLine WeylShift DivisorGrowth FourthDiff Primitive Rectangle PlaneCounts FourierIntegral Interval ScaleLaws MixedEnergy TupleWeight LatticeTransport Proposition MomentDef ShiftIntegral UniformScale Exceptional Chart MomentLift EquationFour TupleCount Reduction TupleInject Sixth H_upper ConcretePlane LatticeChart CubicBound FiniteMoment UniformCubic QuarticMoment UniformFour
replay_group Review

