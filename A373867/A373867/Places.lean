import A373867.Ratios

/-!
Adapts arguments from OpenAI, Apache 2.0, OAI.NumberTheory.Beal.Cyclic.DegreeSixBound.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean
The local argument uses the square peeling rule with a quadratic ratio and new losses.
-/
noncomputable section
set_option autoImplicit false
namespace Leyland
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : Nat.Primes} {U V : PadicAlgCl p.val} {A D C B : ℕ}

def Good (p : Nat.Primes) (U V : PadicAlgCl p.val) (g : ℝ) : Prop :=
  Local hex p 2 ((U+V)/(U-V)) g ∧
    0 ≤ hex.padMin (U+V) (U-V) ∧ hex.padMin (U+V) (U-V) ≤ w p

lemma split_good {α β g : ℝ}
    (h₁ : JExact (U+V) α (α-1)) (h₂ : JExact (U-V) β (β-1))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hw : min α β ≤ w p)
    (hg : g ≤ -w3 p/2 - 1) : Good p U V g := by
  refine ⟨inactive_jet (h₁.div_loss h₂) (by norm_num) hg, ?_⟩
  rw [padMin, h₁.padVal, h₂.padVal, show (hex.n : ℝ) = 3 by norm_num [n]]
  constructor
  · exact mul_nonneg (by norm_num) (le_min hα hβ)
  · linarith [(w_bd p).1]

lemma pair_at_D (h : Data A D C B) (hU : U^2 = C) (hV : V^2 = A)
    (hd : p.val ∣ D) : Good p U V (gain A B p) := by
  have ha : ¬p.val ∣ A := fun ha =>
    p.property.not_dvd_one (h.cop.gcd_eq_one ▸ Nat.dvd_gcd ha hd)
  have hD : JExact (U^2-V^2) (val p D) (val p D-1) := by
    rw [hU,hV,← h.add,Nat.cast_add,add_sub_cancel_left]
    exact val_exact h.dp p
  have hv := (sq_unit h.ap hV ha).mono (show (0:ℝ)-1 ≤ 0-w p by linarith [(w_bd p).2])
  obtain ⟨hm,hb⟩ := h.heavy' p p.property hd
  have hm' : 2 ≤ val p D := by exact_mod_cast hm
  have w' := w_bd p
  have hi : VExact p.val (2 : PadicAlgCl p.val) (w p) := VExact.two
  have hg : gain A B p ≤ -w3 p/2-1 := by
    rw [gain,val_zero ha]
    linarith [val_pos h.bp hb,(w3_bd p).1]
  rcases hD.peel_sq hv hi (by linarith) (by linarith) with ⟨f,g⟩|⟨f,g⟩
  · exact split_good g f w'.1 (by linarith) (min_le_left ..) hg
  · exact split_good f g (by linarith) w'.1 (min_le_right ..) hg

lemma near_one (hY : JExact (U-V) 0 (0-w p)) (ha : 0 < A) (hV : V^2 = A) :
    JBound ((U+V)/(U-V) - 1) (val p A/2) (val p A/2-1) := by
  have ht : VExact p.val (2 : PadicAlgCl p.val) (w p) := VExact.two
  have hm := ((JExact.two_of ht).bound.mul (sq_jet ha hV).bound).div hY
  rw [show (U+V)/(U-V) - 1 = (2*V)/(U-V) by field_simp [hY.val.ne]; ring]
  refine hm.mono (by linarith [(w_bd p).1]) ?_
  apply le_min
  · linarith
  · rw [le_neg_add_iff_add_le]
    apply le_min <;> linarith [(w_bd p).1]

lemma unit_good {c g : ℝ} (h₁ : JExact (U+V) 0 (0-c)) (h₂ : JExact (U-V) 0 (0-c))
    (hl : Local hex p 2 ((U+V)/(U-V)) g) : Good p U V g := by
  refine ⟨hl,?_⟩
  rw [padMin,h₁.padVal,h₂.padVal,min_self,mul_zero]
  exact ⟨le_rfl,(w_bd p).1⟩

lemma pair_at_A (h : Data A D C B) (hU : U^2 = C) (hV : V^2 = A)
    (hD : VExact p.val ((U+V)*(U-V)) 0)
    (ha : p.val ∣ A) : Good p U V (gain A B p) := by
  have hc : ¬p.val ∣ C := by
    intro hc
    have hd := (Nat.dvd_add_right ha).mp (show p.val ∣ A+D from h.add ▸ hc)
    exact p.property.not_dvd_one (h.cop.gcd_eq_one ▸ Nat.dvd_gcd ha hd)
  obtain ⟨hm,hb⟩ := h.heavy p p.property ha
  have ht : 2 ≤ val p A := by exact_mod_cast hm
  have hu := (sq_unit h.cp hU hc).bound
  have hv : JBound V 0 (0-w p) :=
    (sq_jet h.ap hV).bound.mono (by linarith) (by linarith)
  obtain ⟨h₁,h₂⟩ := unit_split hD hu hv
  have hq := h₁.div_loss h₂
  rw [sub_zero] at hq
  apply unit_good h₁ h₂
  apply active_jet (near_one h₂ h.ap hV) hq ht
  · intro hlt
    have hi : A.factorization p.val < 5 := by exact_mod_cast hlt
    exact_mod_cast (show A.factorization p.val ≤ 4 by omega)
  · unfold gain
    linarith [val_pos h.bp hb]

lemma pair_at_prime (h : Data A D C B) (hU : U^2 = C) (hV : V^2 = A) :
    Good p U V (gain A B p) := by
  by_cases hd : p.val ∣ D
  · exact pair_at_D h hU hV hd
  have hD : VExact p.val ((U+V)*(U-V)) 0 := by
    rw [← sq_sub_sq,hU,hV,← h.add,Nat.cast_add,add_sub_cancel_left]
    have he := (val_exact h.dp p).val
    rw [val_zero hd] at he
    exact he
  by_cases ha : p.val ∣ A
  · exact pair_at_A h hU hV hD ha
  have hb : 0 ≤ val p B := Nat.cast_nonneg _
  have hc := sq_int h.cp hU hb (fun he => val_pos h.bp (h.simple p p.property he))
  have hv := (sq_unit h.ap hV ha).bound.mono le_rfl (show 0-(w p + val p B) ≤ 0-w p by linarith)
  obtain ⟨h₁,h₂⟩ := unit_split hD hc hv
  apply unit_good h₁ h₂
  apply inactive_jet (h₁.div_loss h₂) (by linarith [(w_bd p).1])
  rw [gain,val_zero ha]
  linarith [(w3_bd p).1]

end Leyland
#print axioms Leyland.pair_at_prime
