#!/usr/bin/env bash
# Run from the project root after building, with lake env bash review/check_exports.sh
set -euo pipefail
mkdir -p .lake/review
out=.lake/review
quotient=(Quot Quot.mk Quot.lift Quot.ind)
names=(FactorialSeparation.separation FactorialSeparation.brocard_pairs)
axioms=(propext Quot.sound Classical.choice)
prim=(Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land
  Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce
  Nat String String.mk Char optParam autoParam semiOutParam outParam)
for module in Challenge RegistrySolution; do
  echo "Exporting $module"
  leanexport "$module" -- "${quotient[@]}" "${names[@]}" "${axioms[@]}" "${prim[@]}" > "$out/$module.ndjson.tmp"
  mv "$out/$module.ndjson.tmp" "$out/$module.ndjson"
done
case "$(uname -s)" in
  Linux) lib="$(lean --print-prefix)/lib/lean/libLake_shared.so" ;;
  Darwin) lib="$(lean --print-prefix)/lib/lean/libLake_shared.dylib" ;;
  *) echo 'Use Lean 4.36.0 on Linux for this export script.' >&2; exit 1 ;;
esac
lean --load-dynlib="$lib" --run review/Compare.lean "$out/Challenge.ndjson" "$out/RegistrySolution.ndjson"
echo "Replaying the exported proof with the Lean kernel."
leanchecker --from-export "$out/RegistrySolution.ndjson"
