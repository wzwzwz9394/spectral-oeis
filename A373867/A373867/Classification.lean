import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import A373867.All

/-!
Proof for OEIS A373867, credited to Gonzalo Martínez.
The definition and theorem type are from the Open Math Agents formalization
credited to @azmiozgen. The argument uses the OpenAI cyclic inequality.
-/

namespace OMA.S_oeis_a373867

/-- A positive natural number equal to a power of exponent at least two. -/
def IsPerfectPower (m : ℕ) : Prop := 0 < m ∧ ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = m

open Leyland Leyland.Verify
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem viaGlobal (g : Global Shape.Local) :
    ∀ x y : ℕ, 1 < x → x < y → (IsPerfectPower (x ^ y + y ^ x) ↔ (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) := by
  intro x y hx hxy
  constructor
  · rintro ⟨_,b,r,hr,hp⟩
    exact solve g all_rows hx hxy hr hp.symm
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨by decide, 2, 5, by decide, by decide⟩
    · exact ⟨by decide, 10, 2, by decide, by decide⟩

theorem viaSpectral (h : Spectral.SpectralInequality) :
    ∀ x y : ℕ, 1 < x → x < y → (IsPerfectPower (x ^ y + y ^ x) ↔ (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) :=
  viaGlobal (global_of_spectral h localBridge)

end OMA.S_oeis_a373867
#print axioms OMA.S_oeis_a373867.viaGlobal
#print axioms OMA.S_oeis_a373867.viaSpectral
#check OMA.S_oeis_a373867.viaSpectral
