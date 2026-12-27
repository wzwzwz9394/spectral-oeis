import A247838.Global

namespace OMA.S_oeis_a247838
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber Real

lemma rate_five : six.Valid 5 (11/25) := by
  apply valid_of (w := 0.97979) <;> norm_num

lemma rate_eleven : six.Valid 11 (23/50) := by
  apply valid_of (w := 0.99585) <;> norm_num

lemma reduced_cap (g : Global Shape.Local) {p n q b u j : ℕ} {M : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hn : 7 ≤ n)
    (he : repunit p n = q^b) (hu : 0 < u) (hju : u ≤ j)
    (hsub : j ≤ (j-u)*n) (hsmall : (2^36:ℕ)^(j-u) ≤ 41^(3*u))
    (hm : M ≤ (b : ℝ)) (hv : six.Valid M ((j:ℝ)/(3*u))) :
    p^((j-u)*n-j) < 41^(3*u) := by
  by_cases hh : 2^36 ≤ p^n
  · have hd : q^b ∣ p^n-1 := by
      rw [← he, ← geom_sum_mul_of_one_le hp.one_lt.le]
      exact dvd_mul_right _ _
    have h := signed_estimate g (X := (1:ℤ)) (Y := (p^n:ℕ)) (D := 1)
      (H := p^n) (x := 1) (y := p^n)
      (by decide) (by omega) hp.pos hq.pos (show 6 ≤ n by omega) (by simp)
      rfl (by simp) (by simp) (by omega) (by omega) le_rfl hh
      (show q^b ∣ _ by rwa [show ((1:ℤ)- (p^n:ℕ)).natAbs = p^n-1 by omega])
      hm (by positivity) hv
    have hpow := pred_pow_lt hp.one_lt (show 1 < n by omega)
    rw [he] at hpow
    have hp0 := hp.pos
    have hpLog := log_lt_log (by positivity : (0:ℝ) < (p:ℝ)^(n-1))
      (show (p:ℝ)^(n-1) < (↑(q^b:ℕ):ℝ) by exact_mod_cast hpow)
    rw [log_pow,Nat.cast_sub (by omega),Nat.cast_one] at hpLog
    rw [Nat.cast_one,log_one,mul_zero,sub_zero,Nat.cast_pow p n, log_pow] at h
    have hem := (div_mul_eq_mul_div (j:ℝ) (3*u) (log (↑(q^b:ℕ):ℝ))) ▸ h
    have hmul := (div_le_iff₀ (by positivity : 0 < (3:ℝ)*u)).mp hem
    have hr : (p:ℝ)^((j-u)*n-j) < 41^(3*u) := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_pow, log_pow, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_sub hju]
      push_cast
      linarith only [hmul,mul_le_mul_of_nonneg_left hpLog.le (Nat.cast_nonneg (α := ℝ) j),
        mul_lt_mul_of_pos_right log41_bound (show 0 < (u:ℝ) by positivity)]
    exact_mod_cast hr
  · calc
      _ ≤ p^((j-u)*n) := Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _)
      _ = (p^n)^(j-u) := by rw [← pow_mul,Nat.mul_comm]
      _ < (2^36)^(j-u) := Nat.pow_lt_pow_left (by omega) (by by_contra h; rw [h,zero_mul] at hsub; omega)
      _ ≤ _ := hsmall

theorem cap_three (g : Global Shape.Local) {p n q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hn : 7 ≤ n)
    (he : repunit p n = q^3) : p^(n-6) < 41^15 := by
  simpa only [show ((6:ℕ)-5)=1 by decide,one_mul] using
    (reduced_cap g (u:=5) (j:=6) (M:=3) hp hq hn he (by decide) (by decide)
    (by omega) (by decide +kernel) (by norm_num) (by norm_num; exact rate_three))

theorem cap_five (g : Global Shape.Local) {p n q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hn : 7 ≤ n) (hb : 5 ≤ b)
    (he : repunit p n = q^b) : p^(8*n-33) < 41^75 :=
  reduced_cap g (u:=25) (j:=33) (M:=5) hp hq hn he (by decide) (by decide)
    (by omega) (by decide +kernel) (by exact_mod_cast hb) (by norm_num; exact rate_five)

theorem cap_eleven (g : Global Shape.Local) {p q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hb : 11 ≤ b)
    (he : repunit p 7 = q^b) : p^64 < 41^150 :=
  reduced_cap g (u:=50) (j:=69) (M:=11) hp hq (by decide) he (by decide) (by decide)
    (by decide) (by decide +kernel) (by exact_mod_cast hb) (by norm_num; exact rate_eleven)

end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.cap_eleven
