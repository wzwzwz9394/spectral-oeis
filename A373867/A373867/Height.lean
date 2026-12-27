import A373867.Places

/-!
Adapts arguments from OpenAI, Apache 2.0, OAI.NumberTheory.Beal.Cyclic.DegreeSixBound.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean
The envelope and height comparison use different inputs and a different frequency.
-/
noncomputable section
set_option autoImplicit false
namespace Leyland
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {A D C B : ℕ}

lemma envelope (h : Data A D C B) {U V : Qbar} (hU : U^2 = C) (hV : V^2 = A)
    (ω : Qbar) :
    ∃ R : Finset Qbar, R.card = 2 ∧ (U+V)/(U-V) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let t := (U+V)/(U-V)
  have hu : U ≠ 0 := by
    intro eq
    rw [eq,zero_pow (by decide)] at hU
    exact h.cp.ne' (by exact_mod_cast hU.symm)
  have hv : V ≠ 0 := by
    intro eq
    rw [eq,zero_pow (by decide)] at hV
    exact h.ap.ne' (by exact_mod_cast hV.symm)
  have hp : (U+V)*(U-V) ≠ 0 := by
    rw [← sq_sub_sq,hU,hV,← h.add,Nat.cast_add,add_sub_cancel_left]
    exact_mod_cast h.dp.ne'
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp
  have hne : t ≠ t⁻¹ := by
    unfold t
    rw [Ne,inv_div,div_eq_div_iff hy hx]
    intro he
    apply mul_ne_zero hu hv
    linear_combination he/4
  refine ⟨{t,t⁻¹},Finset.card_pair hne,by simp [t], ?_, ?_⟩
  · intro z hz σ
    have fixroots {x : Qbar} {m : ℕ} (e : x^2 = m) : σ x = x ∨ σ x = -x := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg,← map_pow,e,map_natCast]
    have e : σ t = t ∨ σ t = t⁻¹ := by
      unfold t
      rw [map_div₀,map_add,map_sub,inv_div]
      rcases fixroots hU with e|e <;> rcases fixroots hV with f|f <;> rw [e,f]
      · exact Or.inl rfl
      · right; rw [sub_neg_eq_add,← sub_eq_add_neg]
      · right; rw [show -U+V = -(U-V) by ring,show -U-V = -(U+V) by ring,
          neg_div_neg_eq]
      · left; rw [show -U + -V = -(U+V) by ring,show -U - -V = -(U-V) by ring,
          neg_div_neg_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl|rfl <;> rcases e with e|e <;> simp [map_inv₀,e]
  · intro z hz
    have nz : z ≠ 0 := by
      have nt : t ≠ 0 := div_ne_zero hx hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact nt
      · exact inv_ne_zero nt
    have e : z ≠ z⁻¹ := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact hne
      · simpa using hne.symm
    exact ⟨nz,fun a => e (by rw [a,inv_one]),fun a => e (by rw [a,inv_neg,inv_one])⟩

lemma arch (h : Data A D C B) {U V : ℂ} (hU : U^2 = C) (hV : V^2 = A) :
    log (‖U+V‖ ^ ((2:ℝ)/hex.n) + ‖U-V‖ ^ ((2:ℝ)/hex.n)) ≤
      (1/3)*log C + 2*log 2 := by
  have hu : ‖U‖^2 = (C:ℝ) := by rw [← norm_pow,hU]; simp
  have hv : ‖V‖^2 = (A:ℝ) := by rw [← norm_pow,hV]; simp
  have hc : 0 < (C:ℝ) := by exact_mod_cast h.cp
  have ha : (A:ℝ) ≤ C := by exact_mod_cast (h.add ▸ Nat.le_add_right A D)
  have hp : (U+V)*(U-V) ≠ 0 := by
    rw [← sq_sub_sq,hU,hV,← h.add,Nat.cast_add,add_sub_cancel_left]
    exact_mod_cast h.dp.ne'
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp
  have e (W : ℂ) (hw : ‖W‖ ≤ ‖U‖ + ‖V‖) :
      ‖W‖^((2:ℝ)/hex.n) ≤ (4*C:ℝ)^((1:ℝ)/3) := by
    rw [show (2:ℝ)/hex.n = (↑(2:ℕ):ℝ) * (1/3) by norm_num [n],
      Real.rpow_natCast_mul (norm_nonneg _)]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    calc
      ‖W‖^2 ≤ (‖U‖ + ‖V‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hw _
      _ ≤ 4*C := by nlinarith [sq_nonneg (‖U‖-‖V‖)]
  refine (Real.log_le_log (add_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _))
    (add_le_add (e _ (norm_add_le _ _)) (e _ (norm_sub_le _ _)))).trans ?_
  rw [← two_mul,log_mul (by norm_num) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) hc.ne',show (4:ℝ)=2^2 by norm_num,log_pow]
  push_cast
  linarith only [log_two_gt_d9]

lemma prime_gain (A B : ℕ) :
    HasPrimeSum (gain A B) (9/25*log A - log B - log 2 - log 3) :=
  ((((HasPrimeSum.factorization A).const_mul (9/25)).sub
    (HasPrimeSum.factorization B)).sub HasPrimeSum.two).sub HasPrimeSum.three

lemma logarithmic (gl : Global Shape.Local) (h : Data A D C B)
    (hbig : 30 ≤ log C) :
    9/25*log A - log B - log 2 - log 3 ≤
      (1/3)*log C + 2*log 2 + log 3/2 + max 0 (log 3 + 6*log 2 - 4.83) := by
  obtain ⟨U,hU⟩ := IsAlgClosed.exists_pow_nat_eq (C:Qbar) (show 0 < 2 by decide)
  obtain ⟨V,hV⟩ := IsAlgClosed.exists_pow_nat_eq (A:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω,hω⟩ := hex.exists_root Qbar
  obtain ⟨R,nR,mem,stab,avoid⟩ := envelope h hU hV ω
  have hg := prime_gain A B
  have hw : HasPrimeSum w (log 2) := HasPrimeSum.two
  have b := gl hex ω R (fun _ : Unit => U+V) (fun _ => U-V) 2
    (1/3 * log C + 2*log 2) (gain A B) w hω stab avoid (fun _ => mem)
    (by norm_num) hg.fin hw.fin
  have bound := b (by
      intro i σ
      rw [map_add,map_sub]
      exact arch h (by rw [← map_pow,hU,map_natCast]) (by rw [← map_pow,hV,map_natCast]))
    (by
      intro p σ
      have good : Good p (σ U) (σ V) (gain A B p) :=
        pair_at_prime h (by rw [← map_pow,hU,map_natCast]) (by rw [← map_pow,hV,map_natCast])
      refine ⟨fun _ => gain A B p, ?_, ?_⟩
      · intro i
        rw [map_add,map_sub]
        exact ⟨good.1,good.2.2⟩
      · simpa [map_add,map_sub] using good.2.1)
    (by rw [hw.eq]; linarith only [hbig,log_two_gt_d9])
  rw [hg.eq,nR] at bound
  norm_num [delta,e,n,budget] at bound
  rw [Real.log_sqrt (by norm_num : (0:ℝ) ≤ 3)] at bound
  rw [show log 3 + (2 * log 2 + 2 * (2 * log 2) - 483 / 100) =
      log 3 + 6 * log 2 - 4.83 by ring] at bound
  linarith only [bound]

theorem height (gl : Global Shape.Local) (h : Data A D C B) :
    2/75 * log C ≤ log B + 5 := by
  by_cases hbig : 30 ≤ log C
  · have hL := logarithmic gl h hbig
    have hC : log C ≤ log 2 + log A := by
      have ha : 0 < (A:ℝ) := by exact_mod_cast h.ap
      rw [← log_mul (by norm_num) ha.ne']
      apply Real.log_le_log (by exact_mod_cast h.cp)
      exact_mod_cast (show C ≤ 2*A by have := h.le; have := h.add; omega)
    have hM : max 0 (log 3 + 6*log 2 - 4.83) ≤ 0.47 := by
      apply max_le <;> linarith only [log_two_lt_d9,log_three_lt_d9]
    linarith only [hL,hC,hM,log_two_lt_d9,log_three_lt_d9]
  · linarith only [hbig,Real.log_natCast_nonneg B]

end Leyland
#print axioms Leyland.height
