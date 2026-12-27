import A068869

/- Independent statement audit. Only the verified source package is imported. -/
namespace OMA.S_oeis_a068869

example (n : ℕ) : a n = sInf {k : ℕ | IsSquare (Nat.factorial n + k)} := rfl
example : ∀ n : ℕ, 1 ≤ n → a n ≠ n ^ 2 := OMA.S_oeis_a068869.main

#check @OMA.S_oeis_a068869.main
#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms Brocard.FiberCalc.signed_of_global
#print axioms ShiftFactorial.signed_comparison
#print axioms ShiftFactorial.split
#print axioms ShiftSieve.finite_no_square
#print axioms OMA.S_oeis_a068869.main

end OMA.S_oeis_a068869
