import A373867

namespace OMA.S_oeis_a373867

example (m : ℕ) : IsPerfectPower m ↔ (0 < m ∧ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = m) := Iff.rfl

example :
    ∀ x y : ℕ, 1 < x → x < y → (IsPerfectPower (x ^ y + y ^ x) ↔ (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) :=
  OMA.S_oeis_a373867.main

#check @OMA.S_oeis_a373867.main
#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms Leyland.pair_at_prime
#print axioms Leyland.height_nat
#print axioms Leyland.Verify.rejects_sound
#print axioms Leyland.Verify.all_rows
#print axioms OMA.S_oeis_a373867.main
end OMA.S_oeis_a373867
