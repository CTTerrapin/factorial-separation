module

public import Brocard.FiberGlobal
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
public import OAI.NumberTheory.Beal.Cyclic.Bridge
public import OAI.NumberTheory.Beal.SpectralBound.Inequality

@[expose] public section

/-!
The proof term below follows the term in Alex Berish's Solution.lean
(Brocard.pairs). Its purpose here is solely to discharge SignedBound.
-/
namespace Separation

open OAI.NumberTheory.Beal

theorem signed_height : Brocard.FiberCalc.SignedBound :=
  Brocard.FiberCalc.signed_of_global
    (Cyclic.global_of_spectral Spectral.inequality Cyclic.localBridge)

end Separation
