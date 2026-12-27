import A247838.Premise

/-!
A247838, a cyclotomic obstruction to the outer prime when the inner exponent is two.
All proofs here are unconditional.
-/

namespace OMA.S_oeis_a247838
open Finset ArithmeticFunction

lemma repunit_lt_base {x y n : ℕ} (hxy : x < y) (hn : 1 < n) :
    repunit x n < repunit y n := by
  apply sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hxy.le i)
  exact ⟨1, mem_range.mpr hn, by simpa⟩

lemma repunit_mono {x y m n : ℕ} (hxy : x ≤ y) (hmn : m ≤ n) :
    repunit x m ≤ repunit y n := by
  unfold repunit
  calc
    _ ≤ ∑ i ∈ range m, y ^ i := sum_le_sum (fun i _ ↦ Nat.pow_le_pow_left hxy i)
    _ ≤ _ := sum_le_sum_of_subset (range_mono hmn)

lemma repunit_lt_length {x m n : ℕ} (hx : 1 < x) (hmn : m < n) :
    repunit x m < repunit x n := by
  apply lt_of_lt_of_le _ (repunit_mono (le_refl x) (show m+1 ≤ n from hmn))
  simp [repunit, sum_range_succ, pow_pos (show 0 < x by omega)]

lemma pred_pow_lt {x n : ℕ} (hx : 1 < x) (hn : 1 < n) :
    x ^ (n - 1) < repunit x n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := repunit_pos hx (show 0 < j by omega)
  rw [repunit, sum_range_succ, Nat.succ_sub_one]
  exact Nat.lt_add_of_pos_left h

lemma repunit_identity {x n : ℕ} (hx : 1 < x) :
    repunit x n * (x - 1) + 1 = x ^ n := by
  simpa [Nat.sub_add_cancel hx.le, repunit] using geom_sum_mul_add (x-1) n

lemma repunit_add (p m n : ℕ) :
    repunit p (m+n) = repunit p m + p^m*repunit p n := by
  simp [repunit, sum_range_add, pow_add, mul_sum]

lemma odd_repunit_mod_three {p q n : ℕ} (hn : Odd n)
    (heq : repunit p n = q) (hq : q % 3 = 2) : n % 6 = 5 := by
  have hq1 : (q : ZMod 3) ≠ 1 := by
    intro h
    have h' := (ZMod.natCast_eq_natCast_iff q 1 3).1 (by simpa using h)
    unfold Nat.ModEq at h'
    omega
  have hpow : (p : ZMod 3)^n = p := by
    obtain ⟨t, ht⟩ := hn
    rw [ht]
    clear ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, pow_add, ih]
      exact (by decide : ∀ a : ZMod 3, a * a ^ 2 = a) p
  have hg := geom_sum_mul (p : ZMod 3) n
  rw [hpow] at hg
  have hcast : (q : ZMod 3) = ∑ i ∈ range n, (p : ZMod 3)^i := by
    rw [← heq]; simp [repunit]
  rw [← hcast] at hg
  have hp : (p : ZMod 3) = 1 := by
    by_contra hp
    apply hq1
    exact mul_right_cancel₀ (sub_ne_zero.mpr hp) (hg.trans (one_mul _).symm)
  have hqn : q ≡ n [MOD 3] := by
    apply (ZMod.natCast_eq_natCast_iff q n 3).1
    simp [hcast, hp]
  unfold Nat.ModEq at hqn
  have hn' := Nat.odd_iff.mp hn
  omega

lemma cyclotomic_divisor {p n : ℕ} (hp : 1 < p) (hn : n % 6 = 5) :
    p^2 + 1 - p ∣ repunit (repunit p n) 3 := by
  let d := p ^ 2 + 1 - p
  have h0 : (p : ZMod d)^2 + 1 - p = 0 := by
    have h : p ≤ p^2 + 1 := by nlinarith
    have h' := ZMod.natCast_self d
    unfold d at h'
    rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h'
    exact h'
  have h3 : (p : ZMod d)^3 = -1 := by
    linear_combination ((p : ZMod d) + 1) * h0
  have h6 : (p : ZMod d)^6 = 1 := by
    rw [show 6 = 3*2 by rfl, pow_mul, h3]; norm_num
  have hr6 : (repunit p 6 : ZMod d) = 0 := by
    rw [show 6 = 3*2 by rfl, repunit_mul_length hp]
    simp [repunit, geom_sum_two, h3]
  have hr5 : (repunit p 5 : ZMod d) = p - 1 := by
    rw [show 5 = 3+2 by rfl, repunit_add]
    push_cast
    rw [h3]
    norm_num [repunit, sum_range_succ]
    linear_combination h0
  have hcycle (j : ℕ) : (repunit p (6*j+5) : ZMod d) = p - 1 := by
    induction j with
    | zero => simpa using hr5
    | succ j ih =>
      rw [show 6*(j+1)+5 = 6+(6*j+5) by omega, repunit_add]
      push_cast
      rw [hr6, h6, ih, zero_add, one_mul]
  have hq : (repunit p n : ZMod d) = p - 1 := by
    convert hcycle (n / 6) using 3
    omega
  change d ∣ _
  rw [← ZMod.natCast_eq_zero_iff]
  have hr (q : ℕ) : repunit q 3 = 1 + q + q^2 := by
    simp [repunit, sum_range_succ]
  rw [hr]
  push_cast
  rw [hq]
  linear_combination h0

theorem no_three {p q n : ℕ} (hp : 1 < p) (hn : 3 ≤ n) (ho : Odd n)
    (hq : q.Prime) (heq : repunit p n = q) : ¬ (repunit q 3).Prime := by
  have hq3 := (show 3 < repunit 2 3 by decide).trans_le
    (repunit_mono (show 2 ≤ p from hp) hn)
  rw [heq] at hq3
  have hbig : q < repunit q 3 := by
    simp [repunit, sum_range_succ]
    omega
  have hq0 : q % 3 ≠ 0 := by
    intro h
    rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  intro hprime
  by_cases h : q % 3 = 1
  · have h1 : (q : ZMod 3) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff q 1 3).2 (show q ≡ 1 [MOD 3] from h)
    have hd : 3 ∣ repunit q 3 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp [repunit, h1]
      decide
    rcases hprime.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hn' := odd_repunit_mod_three ho heq (show q % 3 = 2 by omega)
  have hd := cyclotomic_divisor hp hn'
  rw [heq] at hd
  have hl : 1 < p^2 + 1 - p := by
    have h : p < p^2 := by nlinarith
    omega
  have hlu : p^2 + 1 - p < repunit p 3 := by
    simp [repunit, sum_range_succ]
    omega
  have hu := hlu.trans_le (repunit_mono (le_refl p) hn)
  rw [heq] at hu
  rcases hprime.eq_one_or_self_of_dvd _ hd with h | h <;> omega

end OMA.S_oeis_a247838
