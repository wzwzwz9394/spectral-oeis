import A373867.Classification
import OAI.NumberTheory.Beal.SpectralBound.Inequality

/-!
A373867, after OEIS and the Open Math Agents statement credited to @azmiozgen.
The auxiliary proof uses the original OpenAI spectral theorem below.
No module from the problem repository is imported.
-/

namespace OMA.S_oeis_a373867

theorem main :
    ∀ x y : ℕ, 1 < x → x < y → (IsPerfectPower (x ^ y + y ^ x) ↔ (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) :=
  viaSpectral OAI.NumberTheory.Beal.Spectral.inequality

end OMA.S_oeis_a373867

#check @OMA.S_oeis_a373867.main
#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms OMA.S_oeis_a373867.main
