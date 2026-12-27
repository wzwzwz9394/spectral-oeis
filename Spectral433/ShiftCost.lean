import Brocard.Sharp

/-!
# Charging the primes dividing n

The following lemmas adapt Brocard/Sharp.lean and Brocard/End.lean,
Alex Berish (Azerite Labs, 2026), Apache-2.0. See BerishLICENSE and BerishNOTICE.
https://github.com/alex-berish/maths/tree/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan
Changes cover division of the factorial by n², including primes p | n and a revised log bound.
-/

namespace ShiftFactorial
open Finset Real Brocard.Kernel Brocard.FiberCalc

private lemma shift_log_on_range {n U : ℕ} (h : U ∣ n.factorial) :
    log U = ∑ p ∈ (range (n + 1)).filter Nat.Prime,
      (U.factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum]
  apply sum_subset
  · intro p hp
    have ne := Finsupp.mem_support_iff.mp hp
    have prime : p.Prime := by
      by_contra bad
      exact ne (Nat.factorization_eq_zero_of_not_prime _ bad)
    have dvd : p ∣ U := by
      by_contra bad
      exact ne (Nat.factorization_eq_zero_of_not_dvd bad)
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (prime_le_of_dvd prime (dvd.trans h))), prime⟩
  · intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]

lemma unaffected {U V n p : ℕ} (hn : 49152 ≤ n) (hp : p.Prime) (hpN : ¬ p ∣ n)
    (hu : 0 < U) (hv : 0 < V) (he : 4 * n^2 * (U*V) = n.factorial) :
    12 ≤ U.factorization p + V.factorization p ∨
    U.factorization p + V.factorization p = n/p := by
  have hx : n.factorial.factorization p =
      Nat.factorization 4 p + (U.factorization p + V.factorization p) := by
    have hn0 : n ≠ 0 := by omega
    have hnn : ¬ p ∣ n^2 := fun hd ↦ hpN (hp.dvd_of_dvd_pow hd)
    rw [← he, Nat.factorization_mul (by positivity) (Nat.mul_pos hu hv).ne',
      Nat.factorization_mul (by decide : 4 ≠ 0) (pow_ne_zero 2 hn0),
      Nat.factorization_mul hu.ne' hv.ne']
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnn, add_zero]
  by_cases h : 14 ≤ n / p
  · left
    have hp2 := hp.two_le
    have lo : (p*(n/p)).factorial.factorization p ≤ n.factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p
    rw [Nat.factorization_factorial_mul hp] at lo
    have ub : Nat.factorization 4 p ≤ 2 :=
      Nat.factorization_le_of_le_pow (by nlinarith [hp2])
    omega
  · right
    have h' : n < 14 * p := (Nat.div_lt_iff_lt_mul hp.pos).mp (by omega)
    have p14 : 14 ≤ p := by omega
    have h2 : n < p^2 := by nlinarith only [h', Nat.mul_le_mul_right p p14]
    have hd : ¬p ∣ 4 := fun bad => by have := Nat.le_of_dvd (by decide : 0 < 4) bad; omega
    have hl : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) h2
    rw [Nat.factorization_factorial hp hl, Nat.factorization_eq_zero_of_not_dvd hd] at hx
    have single : Ico 1 2 = ({1}:Finset ℕ) := by decide
    simpa [single] using hx.symm


/-- Uniform small-order deficit when a prime divides n. -/
lemma bad_cost (k : ℕ) (hk : k < 12) : W k ≤ 3 := by
  interval_cases k <;> norm_num [W]

lemma charged {U V n p : ℕ} (hn : 49152 ≤ n) (hp : p.Prime)
    (hu : 0 < U) (hv : 0 < V) (h : U = V + 1) (he : 4 * n^2 * (U*V) = n.factorial) :
    0.46 * ((U.factorization p : ℝ) + V.factorization p) ≤
      award (U.factorization p) (V.factorization p) +
      award (V.factorization p) (U.factorization p) + W (n/p) + 3*n.factorization p := by
  have hs := atom_or h p hp
  by_cases hd : p ∣ n
  · have hvp : 1 ≤ (n.factorization p : ℝ) :=
      by exact_mod_cast hp.factorization_pos_of_dvd (by omega : n ≠ 0) hd
    let k := U.factorization p + V.factorization p
    by_cases hl : k < 12
    · have hc := pointwise (d := k) hs (Or.inr rfl)
      linarith only [hc, bad_cost k hl, hvp, W_nonneg (n/p)]
    · have hc := pointwise (d := n/p) hs (Or.inl (le_of_not_gt hl))
      linarith only [hc, hvp]
  · have hc := pointwise hs (unaffected hn hp hd hu hv he)
    rwa [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, mul_zero, add_zero]

lemma shifted_pair {U V n : ℕ} (hn : 49152 ≤ n) (he : 4 * n^2 * (U*V) = n.factorial)
    (hv : 0 < V) (h : U = V + 1) (hu : U ∣ n.factorial) (hw : V ∣ n.factorial) :
    0.46 * log ((U : ℝ) * V) ≤ total n U V + total n V U + cost n + 3 * log n := by
  have up : 0 < U := by omega
  have dn := Nat.dvd_factorial (by omega : 0 < n) (le_refl n)
  rw [log_mul (by positivity) (by positivity), shift_log_on_range hu,
    shift_log_on_range hw, shift_log_on_range dn]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (prime_le_cost n)) le_rfl)
  simp only [total, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have pr := (mem_filter.mp hp).2
  have h1 := charged hn pr up hv h he
  have h2 := mul_le_mul_of_nonneg_right h1 (log_natCast_nonneg p)
  linarith only [h2]

theorem combined (bound : SignedBound)
    {U V n : ℕ} (hn : 49152 ≤ n) (hv : 0 < V) (h : U = V + 1) (he : 4 * n^2 * (U * V) = n.factorial) :
    0.46 * log ((U : ℝ) * V) ≤ 1/3 * log ((U : ℝ) * V) +
      cost n + 3 * log n + 16 := by
  have hu : 1 < U := by omega
  have hu' : 0 < U := by omega
  have hpos := cost_nonneg n
  have hd : U * V ∣ n.factorial := he ▸ dvd_mul_left (U * V) (4 * n^2)
  have du := (dvd_mul_right U V).trans hd
  have dv := (dvd_mul_left V U).trans hd
  have hp := shifted_pair hn he hv h du dv
  rw [log_mul (by positivity) (by positivity)] at hp ⊢
  by_cases small : log U + log V ≤ 60
  · linarith only [hpos, small, log_natCast_nonneg n]
  have le : log V ≤ log U :=
    log_le_log (by positivity) (by exact_mod_cast show V ≤ U from by omega)
  have le' : log U ≤ log 2 + log V := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast show U ≤ 2 * V from by omega)
  have big : 27 ≤ log V := by linarith only [small, le', log_two_lt_d9]
  have v2 : 1 < V := by
    by_contra bad
    have e : V = 1 := by omega
    norm_num [e] at big
  have pos := bound U (by simp) (by omega) hu hv du dv (big.trans le)
  have neg := bound (-(V : ℤ)) (by simp) (by omega) v2 hu' dv du big
  linarith only [hp, pos, neg]

private lemma fiber_tangent (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * log n - n + 1 ≤ log n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have pos : 0 < (n : ℝ) := by positivity
    have g := log_le_sub_one_of_pos (div_pos (show 0 < (n : ℝ) + 1 by positivity) pos)
    rw [log_div (by positivity) pos.ne'] at g
    have step := mul_le_mul_of_nonneg_left g pos.le
    rw [mul_sub (n : ℝ) ((_ + 1) / n), mul_div_cancel₀ _ pos.ne', mul_one] at step
    rw [Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Nat.cast_succ]
    linarith only [step, ih]

private lemma log_cut : (10.79 : ℝ) < log 49152 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2^156 / 49152^10 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h
  norm_num at h ⊢
  linarith only [h, log_two_gt_d9]

private lemma log_control {x : ℝ} (hx : 49152 ≤ x) :
    log x ≤ x/4096 + 8 := by
  have pos : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x / 2^12 by positivity)
  rw [log_div pos.ne' (by norm_num), log_pow] at h
  norm_num at h
  linarith only [h, log_two_lt_d9]


/-- Bound the tail, with only the explicitly displayed comparison left to supply. -/
theorem exclude_tail (cmp : SignedBound) {n U V : ℕ} (hn : 49152 ≤ n)
    (hv : 0 < V) (h : U = V + 1) (he : 4 * n^2 * (U*V) = n.factorial) : False := by
  have hu : 0 < U := by omega
  have hn0 : 0 < n := by omega
  have hn' : (49152:ℝ) ≤ n := by exact_mod_cast hn
  have hnlog := log_cut.le.trans (log_le_log (by norm_num) hn')
  have hl := mul_le_mul_of_nonneg_left hnlog (Nat.cast_nonneg n)
  have hf := fiber_tangent n (by omega)
  have h4 : (n.factorial:ℝ) = 4 * (n:ℝ)^2 * ((U:ℝ) * V) := by exact_mod_cast he.symm
  rw [h4, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    show (4:ℝ) = 2^2 by norm_num, log_pow, log_pow, Nat.cast_ofNat] at hf
  linarith only [hf, hl, hn', log_two_lt_d9, log_control hn', cost_upper _ hn,
    combined cmp hn hv h he]

end ShiftFactorial

#print axioms ShiftFactorial.shifted_pair
#print axioms ShiftFactorial.exclude_tail
