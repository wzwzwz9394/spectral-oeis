import A247838.Port
/-!
Direct numerical certificates for the cyclic rate and expense.
No custom tactic is used. The lower bounds for exponentials are checked
with the arithmetic lemma from OpenAI's Numerics/Exp.lean.
-/
namespace OMA.S_oeis_a247838
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Numerics OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber Real

lemma checked_exp (x y : Q) (h : x.ble (y.expLower 20 (2^72)) = true) :
    x.val ≤ exp y.val := ((Q.ble_spec x _).mp h).trans (y.expLower_le _ _)

lemma expense_bound : six.expense 1 ≤ 3.01 := by
  have h31 : log (31/8) ≤ 1.355 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := checked_exp ⟨31,8⟩ ⟨1355,1000⟩ (by decide +kernel)
    norm_num [Q.val, Q.den] at h ⊢
    exact h
  have h23 : 1.056 ≤ log (23/8) := by
    have h := checked_exp ⟨8,23⟩ ⟨-1056,1000⟩ (by decide +kernel)
    norm_num [Q.val, Q.den] at h
    have h' : log (8/23) ≤ -1.056 := by
      rw [log_le_iff_le_exp (by norm_num)]
      norm_num
      exact h
    rw [show (8:ℝ)/23 = (23/8 : ℝ)⁻¹ by norm_num, log_inv] at h'
    linarith
  have h6 : log 6 ≤ 1.792 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := checked_exp ⟨6,1⟩ ⟨1792,1000⟩ (by decide +kernel)
    norm_num [Q.val, Q.den] at h ⊢
    exact h
  have h3 : log 3 ≤ 1.099 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := checked_exp ⟨3,1⟩ ⟨1099,1000⟩ (by decide +kernel)
    norm_num [Q.val,Q.den] at h ⊢
    exact h
  have h2 := log_two_lt_d9
  have hsq : log (√3) = log 3 / 2 := Real.log_sqrt (by norm_num)
  norm_num [expense, s, Shape.delta, Shape.e, d, k, Shape.n, budget, q, totalLoss,
    show six ≠ four by decide, show six ≠ three by decide]
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le']
  apply max_le <;> linarith

lemma log41_bound : log 2 + 3.01 < log 41 := by
  have h := checked_exp ⟨1,41⟩ ⟨-371,100⟩ (by decide +kernel)
  norm_num [Q.val,Q.den] at h
  have h' : log (1/41) ≤ -3.71 := by
    rw [log_le_iff_le_exp (by norm_num)]
    norm_num
    exact h
  rw [one_div, log_inv] at h'
  linarith only [h', log_two_lt_d9]

lemma exp_rate {v r : ℝ} (hv : 0 < v) (hr : r^8 ≤ v⁻¹) :
    r ≤ exp (-(log v / 4)/2) := by
  by_contra! h
  have hlt := pow_lt_pow_left₀ h (exp_pos _).le (by decide : (8:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul,
      show (↑(8:ℕ):ℝ) * (-(log v / 4)/2) = -log v by norm_num; ring,
      exp_neg, exp_log hv] at hlt
  exact (not_le_of_gt hlt) hr

lemma valid_of {M j w : ℝ} (hm : 3 ≤ M) (hj : j ≤ (2/3)*((M-1)/M))
    (hw : 0 ≤ w) (hw' : w^2 ≤ ((M-1)/M)*(2-(M-1)/M))
    (hc : 2*j ≤ 2*(0.96467*1.96850*w-1)/(31/8-1) +
        2*(0.73299*1.96850*w-1)/(31/8-1)) :
    six.Valid M j := by
  have h0 := exp_rate (r := 0.96467) (by norm_num : 0 < (4:ℝ)/3) (by norm_num)
  have h1 := exp_rate (r := 0.73299) (by norm_num : 0 < (12:ℝ)) (by norm_num)
  have hq : (1.96850:ℝ) ≤ √(31/8) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 := Real.le_sqrt_of_sq_le hw'
  have hL := mul_le_mul (mul_le_mul h0 hq (by norm_num) (exp_pos _).le) h2 hw (by positivity)
  have hR := mul_le_mul (mul_le_mul h1 hq (by norm_num) (exp_pos _).le) h2 hw (by positivity)
  refine ⟨by simpa [minM] using hm, by simpa [cap] using hj, hc.trans ?_⟩
  simp only [unitGain, Shape.score, s, show (six = four) = False by decide, if_false,
    Shape.weightLog, same, show decide (six = three) = false by decide, q, mul_one]
  apply add_le_add
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub hL le_rfl) (by norm_num)) (by norm_num)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub hR le_rfl) (by norm_num)) (by norm_num)

lemma rate_three : six.Valid 3 (2/5) := by
  apply valid_of (w := 0.94280) <;> norm_num

lemma rate_twelve : six.Valid 12 (11/24) := by
  apply valid_of (w := 0.99652) <;> norm_num

end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.rate_three
#print axioms OMA.S_oeis_a247838.rate_twelve
#print axioms OMA.S_oeis_a247838.expense_bound
