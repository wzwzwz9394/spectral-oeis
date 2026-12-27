import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import A247838.Global

/-!
A247838, client theorem with precisely the external spectral inequality.
The declaration corresponding to the first premise is
OAI.NumberTheory.Beal.Spectral.inequality in openai/math,
lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean.
The proof of that external premise is not part of this file.
-/

namespace OMA.S_oeis_a247838
open ArithmeticFunction OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral

theorem of_spectral (hs : SpectralInequality) (small : Residual) :
    ∀ k : ℕ, 0 < k → (sigma 1 (sigma 1 k)).Prime →
    (∃ S : Finset ℕ, (∀ p ∈ S, IsMersennePrime p) ∧ k = ∏ p ∈ S, p) ∧
      IsMersennePrime (sigma 1 (sigma 1 k)) :=
  of_global (global_of_spectral hs localBridge) small

end OMA.S_oeis_a247838

#check OMA.S_oeis_a247838.of_spectral
#print axioms OMA.S_oeis_a247838.of_spectral
