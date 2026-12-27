import A247838.LengthFive
import OAI.NumberTheory.Beal.SpectralBound.Inequality

/-!
A247838. Independent verification target, OEIS Foundation (CC BY-SA 4.0).
Exact statement by @trador01, open-math-agents e968926c1fa1ed38b3777caa08125004b086b9e6.
-/
namespace OMA.S_oeis_a247838
open ArithmeticFunction
theorem main : ∀ k : ℕ, 0 < k → (sigma 1 (sigma 1 k)).Prime →
    (∃ S : Finset ℕ, (∀ p ∈ S, IsMersennePrime p) ∧ k = ∏ p ∈ S, p) ∧
      IsMersennePrime (sigma 1 (sigma 1 k)) :=
  of_spectral_alone OAI.NumberTheory.Beal.Spectral.inequality

end OMA.S_oeis_a247838

#check OMA.S_oeis_a247838.main
#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms OMA.S_oeis_a247838.tiny
#print axioms OMA.S_oeis_a247838.main
