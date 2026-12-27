import A247838

/- The official type and predicate are repeated here. No direct import of an open problem. -/
namespace OMA.S_oeis_a247838
open ArithmeticFunction

example (p : ℕ) : IsMersennePrime p ↔ p.Prime ∧ ∃ q : ℕ, p = 2 ^ q - 1 := by rfl

example : ∀ k : ℕ, 0 < k → (sigma 1 (sigma 1 k)).Prime →
    (∃ S : Finset ℕ, (∀ p ∈ S, IsMersennePrime p) ∧ k = ∏ p ∈ S, p) ∧
      IsMersennePrime (sigma 1 (sigma 1 k)) := OMA.S_oeis_a247838.main

#check @OMA.S_oeis_a247838.main
#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms OMA.S_oeis_a247838.tiny
#print axioms OMA.S_oeis_a247838.main
end OMA.S_oeis_a247838
