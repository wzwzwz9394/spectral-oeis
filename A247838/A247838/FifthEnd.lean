import A247838.FifthNorm
import A247838.FifthCongruence
namespace Pent247838
open QuadraticAlgebra
noncomputable section

lemma small_place {u : S} {r : ℕ} (hr : 7 ≤ r) (hu : u.norm=1 ∨ u.norm= -1)
    (hd : (r:S) ∣ u+1) (hne : u ≠ -1) :
    ∃ f : S →+* ℝ, r*|f u| < 1/6 := by
  have hu0 : (u+1).norm ≠ 0 := by
    intro h
    have hn : (u+1).norm = 1+(2*u.re-u.im)+u.norm := by
      simp [QuadraticAlgebra.norm_def]
      ring
    have hsq : (2*u.re-u.im)^2=4*u.norm+5*u.im^2 := by
      simp [QuadraticAlgebra.norm_def]; ring
    rcases hu with h'|h'
    · have hh : 2*u.re-u.im= -2 := by omega
      rw [hh,h'] at hsq
      have hi : u.im=0 := by nlinarith
      exact hne (by ext <;> simp <;> omega)
    · have hh : 2*u.re-u.im=0 := by omega
      rw [hh,h'] at hsq
      have hi : u.im=0 := by nlinarith
      omega
  have hd' := map_dvd (QuadraticAlgebra.norm : S →* ℤ) hd
  rw [QuadraticAlgebra.norm_natCast] at hd'
  have hl : (r:ℝ)^2 ≤ |((u+1).norm:ℝ)| := by
    have h0 := Int.le_of_dvd (abs_pos.mpr hu0) ((dvd_abs _ _).mpr hd')
    exact_mod_cast h0
  obtain ⟨f,g,h⟩ := two_places
  have h1 : |f u| * |g u| = 1 := by
    rw [← abs_mul,h]; rcases hu with hh|hh <;> simp [hh]
  have h2 : (r:ℝ)^2 ≤ 2+|f u|+|g u| := by
    rw [← h,map_add,map_add,map_one,map_one] at hl
    apply hl.trans
    rw [abs_mul]
    have h3 := mul_le_mul (abs_add_le (f u) 1) (abs_add_le (g u) 1)
      (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [abs_one] at h3
    linarith only [h3,h1]
  have hr7 : 7 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr' : 6*r+1 < (r:ℝ)^2-3 := by nlinarith
  have aux (x y : ℝ) (hx : 0 ≤ x) (hxy : x*y=1) (hy : x ≤ y)
      (hl : (r:ℝ)^2 ≤ 2+x+y) : r*x < 1/6 := by
    have hx' : x ≤ 1 := by nlinarith only [hx,hxy,hy]
    have hy' : 6*(r:ℝ)+1 ≤ y := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hy' hx,hx,hxy,hr7,show 0 < x by
      by_contra! h
      have h0 : x=0 := by linarith
      rw [h0,zero_mul] at hxy
      norm_num at hxy]
  rcases le_total |f u| |g u| with hfg|hgf
  · exact ⟨f,aux _ _ (abs_nonneg _) h1 hfg h2⟩
  · exact ⟨g,aux _ _ (abs_nonneg _) (by rwa [mul_comm]) hgf (by linarith)⟩

lemma binom_small {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (hr : (r:ℝ)*x < 1/6) :
    2*((1+x)^r-1) < 2/5 := by
  have aux (n : ℕ) : (1-(n:ℝ)*x)*(1+x)^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      have h : (1-((n:ℝ)+1)*x)*(1+x) ≤ 1-n*x := by
        nlinarith only [mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (sq_nonneg x)]
      linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1+x)^n),ih]
  linarith only [aux r,mul_lt_mul_of_pos_right hr (show 0 < (1+x)^r by positivity)]

lemma fixed_bound (f : S →+* ℝ) (F : E →+ ℝ)
    (hF : (F 1 = 1 ∧ F z = 0) ∨ (F 1 = 0 ∧ F z = 1))
    (hc : ∀ u w, F (c u*w)= f u* F w) (j : ℕ) : |F (z^j)| ≤ 2 := by
  have hf : |f t| ≤ 2 := by
    have ht := congrArg f tsq
    simp only [map_mul,map_sub,map_one] at ht
    rw [abs_le]
    constructor <;> nlinarith
  have h1 : z^2 = c (-1)+c t*z := by ext <;> simp [z,sq]
  have h2 : z^3 = c (-t)+c (-t)*z := by ext <;> norm_num [z,t,pow_succ]
  have h3 : z^4 = c t-z := by linear_combination zsum'
  have h0 (u : S) : F (c u) = f u*F 1 := by simpa using hc u 1
  rw [zrem]
  generalize hj : j%5=k
  have hk : k < 5 := by omega
  interval_cases k <;> simp only [h1,h2,h3,pow_zero,pow_one,map_add,map_neg,map_sub,h0,hc,map_one]
  all_goals rcases hF with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [hc,h,h'] <;>
    exact hf

lemma variation (f : S →+* ℝ) (F : E →+ ℝ)
    (hc : ∀ u w, F (c u*w)= f u* F w) (hF : ∀ j, |F (z^j)| ≤ 2)
    (u : S) (a n j : ℕ) :
    |F ((c u+z^a)^n * z^j)- F (z^(a*n+j))| ≤ 2*((1+|f u|)^n-1) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,add_mul,map_add,hc]
    rw [show z^a*((c u+z^a)^n*z^j)=(c u+z^a)^n*z^(a+j) by rw [pow_add]; ring,
      show a*n.succ+j=a*n+(a+j) by rw [Nat.mul_succ]; omega,add_sub_assoc]
    have hu : |F ((c u+z^a)^n*z^j)| ≤ 2*(1+|f u|)^n := by
      have ht := abs_add_le (F ((c u+z^a)^n*z^j)-F (z^(a*n+j))) (F (z^(a*n+j)))
      rw [sub_add_cancel] at ht
      linarith only [ht,ih j,hF (a*n+j)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (f u)),ih (a+j)]

end
end Pent247838
