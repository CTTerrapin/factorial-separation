module

public import Lake.Check.Axioms
public import Lake.Check.Compare

@[expose] public section

/- Calls the matching and axiom checks used by Lean 4.36.0 in
   Lake/CLI/Check.lean, verifyMatch. This is a local review tool.
   Kernel checking of the exported terms is a separate step. -/
open Lean Lake.Check

def main (args : List String) : IO Unit := do
  let [cpath, spath] := args | throw <| IO.userError "Expected challenge and solution exports"
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk cpath .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk spath .read)
  let names : Array Lean.Name := #[`FactorialSeparation.separation, `FactorialSeparation.brocard_pairs]
  let legal : Array Lean.Name := #[`propext, `Quot.sound, `Classical.choice]
  let prim : Array Lean.Name := #[
    `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod, `Nat.beq, `Nat.ble,
    `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight, `String.ofList, `Char.ofNat,
    `List, `eagerReduce, `Nat, `String, `String.mk, `Char, `optParam, `autoParam, `semiOutParam, `outParam]
  IO.ofExcept <| compareAt challenge solution (names ++ legal) #[] prim
  IO.ofExcept <| checkAxioms solution names #[] legal
  IO.println s!"Statement comparison passed: {names}"
  IO.println s!"Axiom check passed. Permitted: {legal}"
