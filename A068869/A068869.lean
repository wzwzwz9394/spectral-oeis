import ShiftTarget
import Brocard.FiberGlobal
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.SpectralBound.Inequality

/-!
# A068869

Statement from OEIS A068869 and LTS statements/oeis-a068869.lean, as recorded in Proof.md.
This file is intended for Alex Berish's original tree under Lean 4.34.1.
The proof of signed_comparison uses the same dependency chain as Brocard.pairs in Solution.lean.
-/

open OAI.NumberTheory.Beal

theorem ShiftFactorial.signed_comparison : Brocard.FiberCalc.SignedBound :=
  Brocard.FiberCalc.signed_of_global
    (Cyclic.global_of_spectral Spectral.inequality Cyclic.localBridge)

namespace OMA.S_oeis_a068869

noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | IsSquare (Nat.factorial n + k)}

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ n ^ 2 :=
  ShiftFactorial.of_signed ShiftFactorial.signed_comparison

end OMA.S_oeis_a068869

#check @OMA.S_oeis_a068869.main
#print axioms ShiftFactorial.signed_comparison
#print axioms OMA.S_oeis_a068869.main
