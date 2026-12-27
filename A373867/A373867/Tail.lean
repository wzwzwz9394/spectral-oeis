import A373867.Normalize

set_option autoImplicit false
namespace Leyland
open Real OAI.NumberTheory.Beal.Cyclic
variable {x y : ℕ}

lemma reduced_le (hx : 1 < x) (hxy : x < y) : (x / Nat.gcd x y)^y ≤ normalized x y := by
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hd : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ hx'
  have hg : content x y ∣ (Nat.gcd x y)^y := by
    rw [← Nat.factorization_le_iff_dvd (pos_g hx y).ne' (pow_pos hd _).ne',
      content,Nat.factorization_gcd (pow_pos hx' _).ne' (pow_pos hy' _).ne',
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_gcd hx'.ne' hy'.ne']
    intro p
    simp only [Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
    change min (y*x.factorization p) (x*y.factorization p) ≤
      y * min (x.factorization p) (y.factorization p)
    rcases le_total (x.factorization p) (y.factorization p) with h|h
    · rw [min_eq_left h]; exact min_le_left ..
    · rw [min_eq_right h]
      exact (min_le_right ..).trans (Nat.mul_le_mul_right _ hxy.le)
  apply Nat.le_of_mul_le_mul_right _ (pos_g hx y)
  rw [normalized_mul]
  calc
    _ ≤ (x/Nat.gcd x y)^y * (Nat.gcd x y)^y :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (pow_pos hd _) hg)
    _ = x^y := by rw [← mul_pow,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    _ ≤ _ := Nat.le_add_right .. 

lemma growth (hx : 8 ≤ x) {k : ℕ} (hk : 2 ≤ k) : (k*x)*2^k ≤ x^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num [pow_two]
    nlinarith
  | succ k hk ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ k*x*2^k*x := by
        have h : (k+1)*2 ≤ k*x := by nlinarith
        convert Nat.mul_le_mul_right (x*2^k) h using 1 <;> ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma exponential_lower (hx : 1 < x) (hxy : x < y) :
    2^y ≤ normalized x y * y^7 := by
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hbase : (x/Nat.gcd x y)^y ≤ normalized x y := reduced_le hx hxy
  by_cases hdiv : x ∣ y
  · have hg : content x y ≤ y^x :=
      Nat.le_of_dvd (pow_pos hy' _) (Nat.gcd_dvd_right _ _)
    have hl : x^y ≤ normalized x y * y^x := by
      calc
        _ ≤ total x y := Nat.le_add_right ..
        _ = normalized x y * content x y := (normalized_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hg
    rcases le_or_gt x 7 with h|h
    · exact (Nat.pow_le_pow_left hx _).trans (hl.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy' h)))
    obtain ⟨k,hk⟩ := hdiv
    have hk' : 2 ≤ k := by
      by_contra! hh
      have := Nat.mul_le_mul_left x (show k ≤ 1 by omega)
      omega
    have h₁ : 2^y*y^x ≤ x^y := by
      rw [hk, mul_comm x k,pow_mul,pow_mul x k,← mul_pow,mul_comm]
      exact Nat.pow_le_pow_left (growth h hk') _
    exact (Nat.le_of_mul_le_mul_right (h₁.trans hl) (pow_pos hy' _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hy' _))
  · have hd := Nat.gcd_dvd_left x y
    have hh : Nat.gcd x y < x :=
      lt_of_le_of_ne (Nat.le_of_dvd hx' hd) (fun he => hdiv (he ▸ Nat.gcd_dvd_right x y))
    have hu : 2 ≤ x / Nat.gcd x y := by
      by_contra! he
      have h := Nat.mul_le_mul_right (Nat.gcd x y) (show x / Nat.gcd x y ≤ 1 by omega)
      rw [Nat.div_mul_cancel hd, one_mul] at h
      omega
    exact ((Nat.pow_le_pow_left hu _).trans hbase).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hy' _))

lemma linear_log (hy : 0 < y) :
    log y ≤ 10 * log 2 + (y:ℝ)/1024 - 1 := by
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < y/1024 by positivity)
  rw [Real.log_div hy'.ne' (by norm_num), show (1024:ℝ)=2^10 by norm_num,Real.log_pow] at h
  norm_num at h
  linarith

set_option exponentiation.threshold 300 in
lemma bound_y (hx : 1 < x) (hxy : x < y)
    (hc : normalized x y ≤ 2^271 * (x*y)^38) : y < 1152 := by
  have hy : 0 < y := by omega
  have hlow : 2^y ≤ 2^271*y^83 := by
    calc
      _ ≤ normalized x y * y^7 := exponential_lower hx hxy
      _ ≤ 2^271 * (y*y)^38 * y^7 := Nat.mul_le_mul_right _
        (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right y hxy.le) _)))
      _ = _ := by ring
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  have hr : (2:ℝ)^y ≤ 2^271*(y:ℝ)^83 := by exact_mod_cast hlow
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  by_contra! hy0
  have hy1 : 1152 ≤ (y:ℝ) := by exact_mod_cast hy0
  linarith only [hl,hy1,linear_log hy,log_two_lt_d9,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le hy'.le]
end Leyland
#print axioms Leyland.bound_y
