import Mathlib

/-!
A247838, elementary ingredients for a conditional proof. Adapted from
https://github.com/lefttosolve2/open-math-agents/tree/e968926c1fa1ed38b3777caa08125004b086b9e6
(Apache-2.0) and the OEIS Foundation, https://oeis.org/A247838 (CC BY-SA 4.0).
* statements/oeis-a247838.lean (@trador01). Definitional part only.
* proofs/oeis-a247821.R1.H1.lean, via @minimumnz. Pell descent only.
* proofs/oeis-a247838.R1.H1.lean. Renamed conclusion and expanded type.
* reductions/oeis-a247838.R1.lean (@loopstudioapp). Extracted prime power lemmas.
* reductions/oeis-a247838.R1.H2.R2.lean (@Air-crypto). Extracted order and parity lemmas.
Local edits: made needed lemmas public and removed imports of the reductions.
-/
/-!
The Pell descent through the classification lemma below is adapted from
@minimumnz's Apache-2.0 proof of A008848.R1.H1. Its source is
https://github.com/lefttosolve2/open-math-agents/blob/3c5af74c4098e30b7f866067318395b4db7c2118/proofs/oeis-a008848.R1.H1.lean .
The original subset conclusion is restated here in prime-power coordinates.
The final argument applies it to the odd divisor sum in A247821.R1.H1.
-/
namespace OMA.OeisA008848H1

open ArithmeticFunction Finset BigOperators

/-- Real evaluation `u * √p + v * √(p - 1)` of a pair `(u, v)`. -/
noncomputable def eval (p u v : ℕ) : ℝ :=
  (u : ℝ) * Real.sqrt (p : ℝ) + (v : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)

/-- Uniqueness of `(u, v)` from `u * √p + v * √(p - 1)` for a prime `p`. -/
lemma eval_injective {p : ℕ} (hp : p.Prime) {u₁ v₁ u₂ v₂ : ℕ}
    (heq : eval p u₁ v₁ = eval p u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hsq : ((u₁ : ℤ) - (u₂ : ℤ)) ^ 2 * (p : ℤ) = ((v₂ : ℤ) - (v₁ : ℤ)) ^ 2 * ((p - 1 : ℕ) : ℤ) := by
    have hreal : (((u₁ : ℤ) - (u₂ : ℤ)) : ℝ) * Real.sqrt (p : ℝ) =
        (((v₂ : ℤ) - (v₁ : ℤ)) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) := by
      unfold eval at heq
      push_cast
      linarith
    have hsq_real : ((((u₁ : ℤ) - (u₂ : ℤ)) : ℝ) * Real.sqrt (p : ℝ)) ^ 2 =
        ((((v₂ : ℤ) - (v₁ : ℤ)) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ 2 := by
      rw [hreal]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), Real.sq_sqrt (Nat.cast_nonneg (p - 1))] at hsq_real
    exact_mod_cast hsq_real
  have hnat : ((u₁ : ℤ) - (u₂ : ℤ)).natAbs ^ 2 * p = ((v₂ : ℤ) - (v₁ : ℤ)).natAbs ^ 2 * (p - 1) := by
    have h1 : (((((u₁ : ℤ) - (u₂ : ℤ)).natAbs ^ 2 * p : ℕ) : ℤ)) =
        (((((v₂ : ℤ) - (v₁ : ℤ)).natAbs ^ 2 * (p - 1) : ℕ) : ℤ)) := by
      push_cast
      rw [sq_abs, sq_abs]
      exact hsq
    exact_mod_cast h1
  set a := ((u₁ : ℤ) - (u₂ : ℤ)).natAbs with ha_def
  set b := ((v₂ : ℤ) - (v₁ : ℤ)).natAbs with hb_def
  have ha0 : a = 0 := by
    by_contra hne
    have hpos : 0 < a ^ 2 * p := Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hne) 2) hp.pos
    have hbne : b ≠ 0 := by
      intro hb0
      rw [hb0] at hnat
      simp at hnat
      omega
    have hcop : ¬ p ∣ (p - 1) := by
      intro hdvd
      have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hval1 : padicValNat p (a ^ 2 * p) = 2 * padicValNat p a + 1 := by
      rw [padicValNat.mul (pow_ne_zero 2 hne) hp.ne_zero, sq, padicValNat.mul hne hne, padicValNat.self hp.one_lt]
      omega
    have hval2 : padicValNat p (b ^ 2 * (p - 1)) = 2 * padicValNat p b := by
      rw [padicValNat.mul (pow_ne_zero 2 hbne) (by omega), sq, padicValNat.mul hbne hbne,
        padicValNat.eq_zero_of_not_dvd hcop, add_zero]
      omega
    rw [hnat] at hval1
    omega
  have hb0 : b = 0 := by
    rw [ha0] at hnat
    simp at hnat
    rcases hnat with h | h
    · exact h
    · omega
  have hu : (u₁ : ℤ) - (u₂ : ℤ) = 0 := Int.natAbs_eq_zero.mp ha0
  have hv : (v₂ : ℤ) - (v₁ : ℤ) = 0 := Int.natAbs_eq_zero.mp hb0
  exact ⟨by omega, by omega⟩

/-- Recursive odd powers `(√p + √(p - 1))^(2h + 1)`. -/
def recUV (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | h + 1 =>
    let (u, v) := recUV p h
    ((2 * p - 1) * u + 2 * (p - 1) * v, 2 * p * u + (2 * p - 1) * v)

lemma eval_recUV {p : ℕ} (hp : 1 ≤ p) (h : ℕ) :
    eval p (recUV p h).1 (recUV p h).2 =
      (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * h + 1) := by
  induction h with
  | zero =>
    simp [recUV, eval]
  | succ h ih =>
    have hpow : (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * (h + 1) + 1) =
        (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * h + 1) *
          (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ 2 := by
      rw [show 2 * (h + 1) + 1 = (2 * h + 1) + 2 by omega, pow_add]
    rw [hpow, ← ih]
    simp only [recUV, eval]
    have hsp : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    have hsp1 : Real.sqrt ((p - 1 : ℕ) : ℝ) ^ 2 = ((p - 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg (p - 1))
    have hcast1 : ((2 * p - 1 : ℕ) : ℝ) = (p : ℝ) + ((p - 1 : ℕ) : ℝ) := by
      have : 2 * p - 1 = p + (p - 1) := by omega
      rw [this]; push_cast; ring
    push_cast
    rw [hcast1]
    set sp := Real.sqrt (p : ℝ)
    set sp1 := Real.sqrt ((p - 1 : ℕ) : ℝ)
    rw [← hsp, ← hsp1]
    ring

/-- Binomial formula for the `√p` coordinate of `(a √p + b √(p - 1))^(2h + 1)`. -/
def oddU (p a b h : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (h + 1),
    (2 * h + 1).choose (2 * r + 1) * a ^ (2 * r + 1) * b ^ (2 * (h - r)) * p ^ r * (p - 1) ^ (h - r)

/-- Binomial formula for the `√(p - 1)` coordinate of `(a √p + b √(p - 1))^(2h + 1)`. -/
def oddV (p a b h : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (h + 1),
    (2 * h + 1).choose (2 * r) * a ^ (2 * r) * b ^ (2 * (h - r) + 1) * p ^ r * (p - 1) ^ (h - r)

lemma eval_oddUV (p a b h : ℕ) :
    eval p (oddU p a b h) (oddV p a b h) =
      ((a : ℝ) * Real.sqrt (p : ℝ) + (b : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ (2 * h + 1) := by
  rw [add_pow]
  have hsp : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hsp1 : Real.sqrt ((p - 1 : ℕ) : ℝ) ^ 2 = ((p - 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg (p - 1))
  have hsplit : ∀ f : ℕ → ℝ,
      ∑ k ∈ Finset.range (2 * h + 2), f k =
        (∑ r ∈ Finset.range (h + 1), f (2 * r + 1)) +
        (∑ r ∈ Finset.range (h + 1), f (2 * r)) := by
    intro f
    induction h with
    | zero =>
      simp [Finset.sum_range_succ]; ring
    | succ h ih =>
      rw [show 2 * (h + 1) + 2 = (2 * h + 2) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (n := h + 1), Finset.sum_range_succ (n := h + 1)]
      have h1 : 2 * h + 2 = 2 * (h + 1) := by omega
      have h2 : 2 * h + 2 + 1 = 2 * (h + 1) + 1 := by omega
      rw [h1, h2]
      ring
  rw [show 2 * h + 1 + 1 = 2 * h + 2 by omega, hsplit]
  unfold eval oddU oddV
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : 2 * h - 2 * r = 2 * (h - r) := by omega
    rw [hsub, mul_pow, mul_pow, pow_succ (Real.sqrt (p : ℝ)),
      pow_mul (Real.sqrt (p : ℝ)) 2 r, hsp,
      pow_mul (Real.sqrt ((p - 1 : ℕ) : ℝ)) 2 (h - r), hsp1]
    ring
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : 2 * h + 1 - 2 * r = 2 * (h - r) + 1 := by omega
    rw [hsub, mul_pow, mul_pow,
      pow_mul (Real.sqrt (p : ℝ)) 2 r, hsp,
      pow_succ (Real.sqrt ((p - 1 : ℕ) : ℝ)),
      pow_mul (Real.sqrt ((p - 1 : ℕ) : ℝ)) 2 (h - r), hsp1]
    ring

lemma recUV_eq_oddUV {p : ℕ} (hp : p.Prime) (h : ℕ) :
    (recUV p h).1 = oddU p 1 1 h ∧ (recUV p h).2 = oddV p 1 1 h := by
  apply eval_injective hp
  rw [eval_recUV hp.one_lt.le, eval_oddUV]
  simp

lemma oddU_dvd_self (p a b h : ℕ) : a ∣ oddU p a b h := by
  unfold oddU
  refine Finset.dvd_sum fun r _ => ?_
  have hd : a ∣ a ^ (2 * r + 1) := by
    rw [pow_succ]; exact dvd_mul_left a _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _

lemma oddU_dvd_of_dvd {p : ℕ} (hp : p.Prime) {h₁ h₂ : ℕ} :
    oddU p 1 1 h₁ ∣ oddU p 1 1 (2 * h₁ * h₂ + h₁ + h₂) := by
  have heq : oddU p 1 1 (2 * h₁ * h₂ + h₁ + h₂) =
      oddU p (oddU p 1 1 h₁) (oddV p 1 1 h₁) h₂ := by
    refine (eval_injective hp (v₁ := oddV p 1 1 (2 * h₁ * h₂ + h₁ + h₂))
      (v₂ := oddV p (oddU p 1 1 h₁) (oddV p 1 1 h₁) h₂) ?_).1
    rw [eval_oddUV, eval_oddUV]
    change _ = (eval p (oddU p 1 1 h₁) (oddV p 1 1 h₁)) ^ (2 * h₂ + 1)
    rw [eval_oddUV]
    simp only [Nat.cast_one, one_mul, ← pow_mul]
    congr 1
    ring
  rw [heq]
  exact oddU_dvd_self p _ _ _

/-- Elementary descent parametrizing all positive solutions of `p u^2 = (p - 1) y^2 + 1`. -/
lemma pell_param {p : ℕ} (hp : 3 ≤ p) :
    ∀ u y : ℕ, 0 < u → 0 < y → p * u ^ 2 = (p - 1) * y ^ 2 + 1 →
      ∃ h : ℕ, u = (recUV p h).1 ∧ y = (recUV p h).2 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro y hu hy hpell
    by_cases hu1 : u = 1
    · subst hu1
      have hy1 : y = 1 := by
        simp only [one_pow, mul_one] at hpell
        have h1 : (p - 1) * y ^ 2 = (p - 1) * 1 := by omega
        have h2 : y ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) h1
        nlinarith
      exact ⟨0, rfl, hy1⟩
    · have hu2 : 2 ≤ u := by omega
      have hy_gt_u : u < y := by
        by_contra! hle
        have : (p - 1) * y ^ 2 ≤ (p - 1) * u ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
        have h1 : p * u ^ 2 = (p - 1) * u ^ 2 + u ^ 2 := by
          have : p = (p - 1) + 1 := by omega
          nlinarith
        nlinarith
      set d : ℕ := y - u with hd_def
      have hd_pos : 0 < d := by omega
      have hy_eq : y = u + d := by omega
      have hu_mul : (u : ℤ) * ((u : ℤ) - 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ)) =
          1 + ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 := by
        have hp_int : (p : ℤ) * (u : ℤ) ^ 2 = ((p - 1 : ℕ) : ℤ) * ((u : ℤ) + (d : ℤ)) ^ 2 + 1 := by
          have : p * u ^ 2 = (p - 1) * (u + d) ^ 2 + 1 := by rw [← hy_eq]; exact hpell
          exact_mod_cast this
        have hp_sub : (p : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 := by omega
        nlinarith
      have hu'_pos_int : 0 < (u : ℤ) - 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) := by
        nlinarith [sq_nonneg (d : ℤ)]
      have h2pd_lt_u : 2 * (p - 1) * d < u := by
        have hcast : ((2 * (p - 1) * d : ℕ) : ℤ) < (u : ℤ) := by push_cast; linarith
        exact_mod_cast hcast
      set u' : ℕ := u - 2 * (p - 1) * d with hu'_def
      have hu'_pos : 0 < u' := by omega
      have hu'_lt_u : u' < u := by
        have : 0 < 2 * (p - 1) * d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd_pos
        omega
      have hu'_lt_d : u' < d := by
        have h1 : (u : ℤ) * (u' : ℤ) = 1 + ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 := by
          have hu'_cast : (u' : ℤ) = (u : ℤ) - 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) := by
            dsimp [u']; rw [Nat.cast_sub h2pd_lt_u.le]; push_cast; ring
          rw [hu'_cast]; exact hu_mul
        have h2 : (1 : ℤ) + ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 < 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 := by
          have hp2 : (2 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by omega
          have hd1 : (1 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
          nlinarith
        have h3 : 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) ^ 2 < (u : ℤ) * (d : ℤ) := by
          have h2' : 2 * ((p - 1 : ℕ) : ℤ) * (d : ℤ) < (u : ℤ) := by omega
          nlinarith
        have h4 : (u : ℤ) * (u' : ℤ) < (u : ℤ) * (d : ℤ) := by linarith
        nlinarith
      set y' : ℕ := d - u' with hy'_def
      have hy'_pos : 0 < y' := by omega
      have hd_eq : d = u' + y' := by omega
      have hu_rec : u = (2 * p - 1) * u' + 2 * (p - 1) * y' := by
        have h1 : u = u' + 2 * (p - 1) * d := by omega
        have h2 : 2 * p - 1 = 1 + 2 * (p - 1) := by omega
        calc u = u' + 2 * (p - 1) * (u' + y') := by rw [h1, hd_eq]
          _ = (1 + 2 * (p - 1)) * u' + 2 * (p - 1) * y' := by ring
          _ = (2 * p - 1) * u' + 2 * (p - 1) * y' := by rw [← h2]
      have hy_rec : y = 2 * p * u' + (2 * p - 1) * y' := by
        have h2p : 2 * p = (2 * p - 1) + 1 := by omega
        have h2p1 : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
        calc y = ((2 * p - 1) * u' + 2 * (p - 1) * y') + (u' + y') := by rw [hy_eq, hu_rec, hd_eq]
          _ = ((2 * p - 1) + 1) * u' + (2 * (p - 1) + 1) * y' := by ring
          _ = 2 * p * u' + (2 * p - 1) * y' := by rw [← h2p, ← h2p1]
      have hpell' : p * u' ^ 2 = (p - 1) * y' ^ 2 + 1 := by
        have h1 : (p : ℤ) * (u : ℤ) ^ 2 = ((p - 1 : ℕ) : ℤ) * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hpell
        have hu_z : (u : ℤ) = (2 * (p : ℤ) - 1) * (u' : ℤ) + 2 * ((p - 1 : ℕ) : ℤ) * (y' : ℤ) := by
          have h2p : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by omega
          have := congrArg (Nat.cast (R := ℤ)) hu_rec
          push_cast at this
          rw [h2p] at this
          exact this
        have hy_z : (y : ℤ) = 2 * (p : ℤ) * (u' : ℤ) + (2 * (p : ℤ) - 1) * (y' : ℤ) := by
          have h2p : ((2 * p - 1 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 := by omega
          have := congrArg (Nat.cast (R := ℤ)) hy_rec
          push_cast at this
          rw [h2p] at this
          exact this
        have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have hident : (p : ℤ) * (u : ℤ) ^ 2 - ((p - 1 : ℕ) : ℤ) * (y : ℤ) ^ 2 =
            (p : ℤ) * (u' : ℤ) ^ 2 - ((p - 1 : ℕ) : ℤ) * (y' : ℤ) ^ 2 := by
          rw [hu_z, hy_z, hp_sub]; ring
        have hres : (p : ℤ) * (u' : ℤ) ^ 2 = ((p - 1 : ℕ) : ℤ) * (y' : ℤ) ^ 2 + 1 := by linarith
        exact_mod_cast hres
      obtain ⟨h, hu', hy'⟩ := ih u' hu'_lt_u y' hu'_pos hy'_pos hpell'
      exact ⟨h + 1, by rw [hu_rec, hu', hy']; rfl, by rw [hy_rec, hu', hy']; rfl⟩

/-- Congruence `oddU p 1 1 h ≡ (2h + 1) * (p - 1)^h (mod p)`. -/
lemma oddU_mod_p (p h : ℕ) :
    oddU p 1 1 h ≡ (2 * h + 1) * (p - 1) ^ h [MOD p] := by
  unfold oddU
  rw [Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.sub_zero, mul_zero, zero_add, Nat.choose_one_right]
  have hdvd : p ∣ ∑ r ∈ Finset.range h,
      (2 * h + 1).choose (2 * (r + 1) + 1) * p ^ (r + 1) * (p - 1) ^ (h - (r + 1)) := by
    refine Finset.dvd_sum fun r _ => ?_
    have hp1 : p ∣ p ^ (r + 1) := by rw [pow_succ]; exact dvd_mul_left p _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1 _) _
  obtain ⟨k, hk⟩ := hdvd
  rw [hk]
  exact Nat.ModEq.add_left_cancel' 0 (by simp [Nat.ModEq, Nat.add_mod])

lemma prime_dvd_oddU_iff {p : ℕ} (hp : p.Prime) (h : ℕ) :
    p ∣ oddU p 1 1 h ↔ p ∣ (2 * h + 1) := by
  have hmod := oddU_mod_p p h
  rw [Nat.ModEq.dvd_iff hmod dvd_rfl, hp.dvd_mul]
  have hcop : ¬ p ∣ (p - 1) ^ h := by
    intro hd
    have hp2 := hp.two_le
    have h1 : p ∣ p - 1 := hp.dvd_of_dvd_pow hd
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) h1
    omega
  simp [hcop]

/-- Lower bound `oddU p 1 1 h ≥ (2h + 1) * (p - 1)^h`. -/
lemma oddU_ge_first_term (p h : ℕ) :
    (2 * h + 1) * (p - 1) ^ h ≤ oddU p 1 1 h := by
  unfold oddU
  have h0 : 0 ∈ Finset.range (h + 1) := Finset.mem_range.mpr (Nat.succ_pos h)
  have hle := Finset.single_le_sum (f := fun r =>
    (2 * h + 1).choose (2 * r + 1) * 1 ^ (2 * r + 1) * 1 ^ (2 * (h - r)) * p ^ r * (p - 1) ^ (h - r))
    (fun _ _ => Nat.zero_le _) h0
  simpa [Nat.choose_one_right] using hle

/-- For prime `p ≥ 5`, `oddU p 1 1 ((p - 1) / 2)` is divisible by `p` but NOT by `p^2`. -/
lemma not_prime_sq_dvd_oddU_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ p ^ 2 ∣ oddU p 1 1 ((p - 1) / 2) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set h := (p - 1) / 2 with hh_def
  have h2h : 2 * h + 1 = p := by omega
  have hh2 : 2 ≤ h := by omega
  unfold oddU
  rw [show h + 1 = (h - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.sub_zero, h2h]
  -- r = 1 term: p.choose 3 * p * (p - 1)^(h - 1), divisible by p^2 since p ∣ p.choose 3
  have hdvd1 : p ^ 2 ∣ p.choose 3 * p * (p - 1) ^ (h - 1) := by
    have hc : p ∣ p.choose 3 := hp.dvd_choose_self (by omega) (by omega)
    obtain ⟨c, hc⟩ := hc
    rw [hc, sq]
    exact ⟨c * (p - 1) ^ (h - 1), by ring⟩
  -- r ≥ 2 terms: each contains p^(r + 2) which is divisible by p^2
  have hdvd_tail : p ^ 2 ∣ ∑ r ∈ Finset.range (h - 1),
      p.choose (2 * (r + 1 + 1) + 1) * p ^ (r + 1 + 1) * (p - 1) ^ (h - (r + 1 + 1)) := by
    refine Finset.dvd_sum fun r _ => ?_
    have hp2 : p ^ 2 ∣ p ^ (r + 1 + 1) := by
      rw [show r + 1 + 1 = r + 2 by omega, pow_add]; exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2 _) _
  intro hdiv
  have hsum_dvd : p ^ 2 ∣ p * (p - 1) ^ h := by
    have h1 := dvd_add hdvd_tail hdvd1
    have h2 : (∑ r ∈ Finset.range (h - 1),
        p.choose (2 * (r + 1 + 1) + 1) * p ^ (r + 1 + 1) * (p - 1) ^ (h - (r + 1 + 1))) +
        p.choose 3 * p * (p - 1) ^ (h - 1) + p * (p - 1) ^ h =
        ((∑ r ∈ Finset.range (h - 1),
          p.choose (2 * (r + 1 + 1) + 1) * p ^ (r + 1 + 1) * (p - 1) ^ (h - (r + 1 + 1))) +
          p.choose 3 * p * (p - 1) ^ (h - 1)) + p * (p - 1) ^ h := by ring
    exact (Nat.dvd_add_right h1).mp (by simpa [add_assoc] using hdiv)
  have hcop : ¬ p ∣ (p - 1) ^ h := by
    intro hd
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hd)
    omega
  rw [sq] at hsum_dvd
  exact hcop ((mul_dvd_mul_iff_left hp.ne_zero).mp hsum_dvd)


theorem pell_classification {p k : ℕ} (hp : p.Prime) (hkpos : 0 < k)
    (hx : IsSquare (p ^ k)) (hsigma' : IsSquare (sigma 1 (p ^ k))) : p ^ k = 81 := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨y, hy⟩ := hsigma'
  -- Since p^k = s * s, k is even: k = 2 * j with j ≥ 1
  have hk_even : Even k := by
    have : Fact p.Prime := ⟨hp⟩
    have hs0 : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact pow_ne_zero k hp.ne_zero hs
    have hval := congrArg (padicValNat p) hs
    rw [padicValNat.prime_pow, padicValNat.mul hs0 hs0] at hval
    exact ⟨padicValNat p s, by omega⟩
  obtain ⟨j, hj⟩ := hk_even
  have hjpos : 1 ≤ j := by omega
  have h2j : k = 2 * j := by omega
  subst h2j
  -- Compute σ(p^(2j)) = ∑ i ∈ range (2j + 1), p^i and multiply by (p - 1)
  have hsigma : sigma 1 (p ^ (2 * j)) = ∑ i ∈ Finset.range (2 * j + 1), p ^ i := by
    rw [sigma_one_apply_prime_pow hp]
  have hgeom_all : ∀ n, (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
      calc (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + (p - 1) * p ^ n + 1
          = ((p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1) + (p - 1) * p ^ n := by ring
        _ = p ^ n + (p - 1) * p ^ n := by rw [ih]
        _ = p ^ n * ((p - 1) + 1) := by ring
        _ = p ^ n * p := by rw [← hp1]
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (2 * j + 1), p ^ i) + 1 = p ^ (2 * j + 1) :=
    hgeom_all (2 * j + 1)
  have hpell : p * (p ^ j) ^ 2 = (p - 1) * y ^ 2 + 1 := by
    have hy2 : sigma 1 (p ^ (2 * j)) = y ^ 2 := by rw [hy, sq]
    rw [hsigma] at hy2
    rw [← hy2, ← pow_mul, mul_comm j 2, ← pow_succ']
    exact hgeom.symm
  -- Rule out p = 2 modulo 4
  have hp3 : 3 ≤ p := by
    by_contra! hlt
    have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    have h2 : 2 * (2 ^ j) ^ 2 = y ^ 2 + 1 := by simpa using hpell
    have h4 : 4 ∣ 2 * (2 ^ j) ^ 2 := by
      have : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := this
      rw [ht]; exact ⟨2 * t ^ 2, by ring⟩
    have hmod : y ^ 2 % 4 = 3 := by omega
    have hsq4 : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
      · left; have : y = 2 * (y / 2) := by omega
        rw [this]; ring_nf; omega
      · right; have : y = 2 * (y / 2) + 1 := by omega
        rw [this]; ring_nf; omega
    omega
  -- Apply Pell parametrization
  have hypos : 0 < y := by
    by_contra! hy0
    have hyz : y = 0 := by omega
    rw [hyz] at hpell
    have : 2 ≤ p * (p ^ j) ^ 2 := by nlinarith [Nat.one_le_pow j p hp.pos]
    omega
  obtain ⟨h, hu_eq, _⟩ := pell_param hp3 (p ^ j) y (pow_pos hp.pos j) hypos hpell
  rw [(recUV_eq_oddUV hp h).1] at hu_eq
  -- p ∣ p^j = oddU p 1 1 h, so p ∣ (2h + 1)
  have hp_dvd_m : p ∣ 2 * h + 1 := by
    rw [← prime_dvd_oddU_iff hp h, ← hu_eq]
    exact dvd_pow_self p (by omega)
  -- Case 1: p ≥ 5 is impossible
  by_cases hp5 : 5 ≤ p
  · have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨q, hq⟩ := hp_dvd_m
    have hq_odd : q % 2 = 1 := by
      by_contra hq0
      have : 2 ∣ q := by omega
      have : 2 ∣ 2 * h + 1 := by rw [hq]; exact dvd_mul_of_dvd_right this p
      omega
    set h₁ := (p - 1) / 2
    set h₂ := (q - 1) / 2
    have hm_eq : h = 2 * h₁ * h₂ + h₁ + h₂ := by
      have : 2 * h₁ + 1 = p := by omega
      have : 2 * h₂ + 1 = q := by omega
      nlinarith
    have hdvd_Up : oddU p 1 1 h₁ ∣ p ^ j := by
      rw [hu_eq, hm_eq]
      exact oddU_dvd_of_dvd hp
    obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_Up
    have ha_le1 : a ≤ 1 := by
      by_contra! ha2
      have hp2_dvd : p ^ 2 ∣ oddU p 1 1 h₁ := by
        rw [ha_eq]; exact Nat.pow_dvd_pow p ha2
      exact not_prime_sq_dvd_oddU_p hp hp5 hp2_dvd
    have hUp_le_p : oddU p 1 1 h₁ ≤ p := by
      rw [ha_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le1 with rfl | rfl
      · simp; omega
      · simp
    have hUp_gt_p : p < oddU p 1 1 h₁ := by
      have hge := oddU_ge_first_term p h₁
      have h2h1 : 2 * h₁ + 1 = p := by omega
      rw [h2h1] at hge
      have hh1_ne : h₁ ≠ 0 := by dsimp [h₁]; omega
      have hpow : 1 < (p - 1) ^ h₁ := one_lt_pow₀ (by omega : 1 < p - 1) hh1_ne
      nlinarith only [hge, hpow, hp5]
    omega
  -- Case 2: p = 3
  · have hp4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp (by decide)
    have hp_eq3 : p = 3 := by omega
    subst hp_eq3
    -- First rule out 9 ∣ (2h + 1) using oddU 3 1 1 4 = 8721 = 17 * 513
    have hnot9 : ¬ 9 ∣ 2 * h + 1 := by
      intro h9
      obtain ⟨q, hq⟩ := h9
      have hq_odd : q % 2 = 1 := by
        by_contra hq0
        have : 2 ∣ q := by omega
        have : 2 ∣ 2 * h + 1 := by rw [hq]; exact dvd_mul_of_dvd_right this 9
        omega
      set h₂ := (q - 1) / 2
      have hm_eq : h = 2 * 4 * h₂ + 4 + h₂ := by omega
      have hdvd9 : oddU 3 1 1 4 ∣ 3 ^ j := by
        rw [hu_eq, hm_eq]; exact oddU_dvd_of_dvd (by decide)
      have hU9 : oddU 3 1 1 4 = 8721 := by
        rw [← (recUV_eq_oddUV (by decide : Nat.Prime 3) 4).1]; rfl
      rw [hU9] at hdvd9
      have h17 : 17 ∣ 3 ^ j := dvd_trans ⟨513, by norm_num⟩ hdvd9
      have h17_3 : 17 ∣ 3 := (by decide : Nat.Prime 17).dvd_of_dvd_pow h17
      omega
    -- Write 2h + 1 = 3 * s with s odd and ¬ 3 ∣ s
    obtain ⟨s, hs_eq⟩ := hp_dvd_m
    have hs_odd : s % 2 = 1 := by
      by_contra hs0
      have : 2 ∣ s := by omega
      have : 2 ∣ 2 * h + 1 := by rw [hs_eq]; exact dvd_mul_of_dvd_right this 3
      omega
    have hnot3s : ¬ 3 ∣ s := by
      intro h3s
      obtain ⟨t, ht⟩ := h3s
      exact hnot9 ⟨t, by linarith⟩
    set h₂ := (s - 1) / 2
    have hm_eq : h = 2 * h₂ * 1 + h₂ + 1 := by omega
    have hdvd_Us : oddU 3 1 1 h₂ ∣ 3 ^ j := by
      rw [hu_eq, hm_eq]
      exact oddU_dvd_of_dvd (by decide)
    have hnot3_Us : ¬ 3 ∣ oddU 3 1 1 h₂ := by
      rw [prime_dvd_oddU_iff (by decide)]
      have : 2 * h₂ + 1 = s := by omega
      rwa [this]
    obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd_Us
    have ha0 : a = 0 := by
      by_contra ha_ne
      exact hnot3_Us (by rw [ha_eq]; exact dvd_pow_self 3 ha_ne)
    have hUs1 : oddU 3 1 1 h₂ = 1 := by rw [ha_eq, ha0]; simp
    have hh2_0 : h₂ = 0 := by
      have hge := oddU_ge_first_term 3 h₂
      rw [hUs1] at hge
      have hpow : 1 ≤ (3 - 1) ^ h₂ := Nat.one_le_pow h₂ 2 (by omega)
      nlinarith only [hge, hpow]
    have hh1 : h = 1 := by omega
    have hU3 : oddU 3 1 1 1 = 9 := by
      rw [← (recUV_eq_oddUV (by decide : Nat.Prime 3) 1).1]; rfl
    rw [hh1, hU3] at hu_eq
    have hj2 : j = 2 := by
      have : 3 ^ j = 3 ^ 2 := by omega
      exact Nat.pow_right_injective (by omega) this
    rw [hj2]
    norm_num

end OMA.OeisA008848H1

namespace OMA.S_oeis_a247838

open ArithmeticFunction

/-- `p` is a Mersenne prime: a prime of the form `2^q - 1`. -/
def IsMersennePrime (p : ℕ) : Prop := p.Prime ∧ ∃ q : ℕ, p = 2 ^ q - 1

open ArithmeticFunction Finset

lemma A247838_split (x c : ℕ) :
    ∑ i ∈ range (c + c), x ^ i = (∑ i ∈ range c, x ^ i) * (1 + x ^ c) := by
  simp [sum_range_add, pow_add, mul_add, sum_mul, mul_comm]

lemma A247838_two {a b m : ℕ} (h : a * b = 2 ^ m) : ∃ j ≤ m, a = 2 ^ j :=
  (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ h)

lemma A247838_key {p m j : ℕ} (hp : 1 < p) (h : ∑ i ∈ range (m + 2), p ^ i = 2 ^ j) :
    m = 0 := by
  cases j
  · simp [sum_range_succ'] at h
    omega
  have := congrArg (· % 2) h
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' p <;> simp [sum_nat_mod, Nat.pow_mod] at this
  · simp [sum_range_succ'] at this
  obtain ⟨_ | _ | c, hc⟩ : Even (m + 2) := Nat.even_iff.2 (by omega)
  · omega
  · omega
  rw [hc, A247838_split] at h
  obtain ⟨a, -, ha⟩ := A247838_two h
  rw [mul_comm] at h
  obtain ⟨b, -, hb⟩ := A247838_two h
  obtain rfl := A247838_key hp ha
  rcases b with _ | _ | b <;> ring_nf at hb <;> omega

theorem pow_two_case : ∀ k e : ℕ, 0 < k → sigma 1 k = 2 ^ e →
    ∃ S : Finset ℕ, (∀ p ∈ S, IsMersennePrime p) ∧ k = ∏ p ∈ S, p := by
  intro k e hk h
  have H : ∀ p, p.Prime → p ∣ k → ¬p * p ∣ k ∧ ∃ j, p = 2 ^ j - 1 := by
    intro p hp hpk
    obtain ⟨_ | a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
    · simp_all
    rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hm).symm,
      sigma_one_apply_prime_pow hp] at h
    obtain ⟨j, -, hj⟩ := A247838_two h
    obtain rfl := A247838_key hp.one_lt hj
    simp [sum_range_succ] at hj
    exact ⟨by simpa [Nat.mul_dvd_mul_iff_left hp.pos] using hm, j, by omega⟩
  exact ⟨k.primeFactors, fun p hp ↦ let ⟨hp, hpk, _⟩ := Nat.mem_primeFactors.1 hp; ⟨hp, (H p hp hpk).2⟩,
    (Nat.prod_primeFactors_of_squarefree (Nat.squarefree_iff_prime_squarefree.2 fun p hp hpp ↦
      (H p hp (dvd_of_mul_left_dvd hpp)).1 hpp)).symm⟩

lemma sigma_eq_one {m : ℕ} (h : sigma 1 m = 1) : m = 1 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · rw [sigma_one_apply] at h
      simp at h
    · rfl
  · exfalso
    have h1 : 1 ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hm
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
    have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h1
    omega

lemma prime_pow_of_sigma_prime {n : ℕ} (hs : (sigma 1 n).Prime) :
    ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_zero hs
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_one hs
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn n.minFac hp.one_lt.ne'
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso
      rw [h, pow_zero, one_mul] at hnm
      exact hm (hnm ▸ Nat.minFac_dvd n)
    · exact h
  have hcop : Nat.Coprime (n.minFac ^ e) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  rcases Nat.prime_mul_iff.1 hs with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨n.minFac, e, hp, he, by rw [sigma_eq_one h, mul_one] at hnm; exact hnm⟩
  · exfalso
    have h1 := sigma_eq_one h
    have : n.minFac ^ e ≥ n.minFac ^ 1 := Nat.pow_le_pow_right hp.pos he
    have := hp.two_le
    rw [pow_one] at *
    omega

lemma sigma_two_pow (e : ℕ) : sigma 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih]
    ring

def repunit (x d : ℕ) : ℕ := ∑ i ∈ range d, x ^ i

lemma length_lt_repunit {x d : ℕ} (hx : 1 < x) (hd : 1 < d) :
    d < repunit x d := by
  have hmem : 1 ∈ range d := mem_range.mpr hd
  calc
    d = ∑ i ∈ range d, (1 : ℕ) := by simp
    _ < repunit x d := by
      unfold repunit
      apply sum_lt_sum (fun i _ => Nat.one_le_pow i x hx.le)
      exact ⟨1, hmem, by simpa⟩

lemma repunit_pos {x : ℕ} (hx : 1 < x) {d : ℕ} (hd : 0 < d) :
    0 < repunit x d := by
  rcases eq_or_lt_of_le (show 1 ≤ d by omega) with he | he
  · simp [← he, repunit]
  · exact hd.trans (length_lt_repunit hx he)

lemma repunit_mul_length {x : ℕ} (hx : 1 < x) (a b : ℕ) :
    repunit x (a * b) = repunit x a * repunit (x ^ a) b := by
  have h (y d : ℕ) (hy : 1 ≤ y) : repunit y d * (y - 1) = y ^ d - 1 := by
    exact geom_sum_mul_of_one_le hy d
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x - 1 by omega)
  calc
    repunit x (a * b) * (x - 1) = x ^ (a * b) - 1 := h x (a * b) hx.le
    _ = repunit (x ^ a) b * (x ^ a - 1) := by
      rw [pow_mul, h (x ^ a) b (Nat.one_le_pow a x hx.le)]
    _ = (repunit x a * repunit (x ^ a) b) * (x - 1) := by
      rw [← h x a hx.le]
      ac_rfl

lemma repunit_dvd {x a d : ℕ} (hx : 1 < x) (h : a ∣ d) :
    repunit x a ∣ repunit x d := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨repunit (x ^ a) b, repunit_mul_length hx a b⟩

lemma q_dvd_of_repunit_dvd {q x d E : ℕ} (hq : q.Prime) (hx : 1 < x)
    (hd : 1 < d) (h : repunit x d ∣ q ^ E) :
    q ∣ repunit x d := by
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq).mp h
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, pow_zero] at hb
    have := length_lt_repunit hx hd
    omega
  exact hb ▸ dvd_pow_self _ hb0

lemma repunit_dvd_not_one_mod {q x d E : ℕ} (hq : q.Prime) (ho : Odd q)
    (hx : 1 < x) (hd : 1 < d) (h : repunit x d ∣ q ^ E) :
    (x : ZMod q) ≠ 1 := by
  let : Fact q.Prime := ⟨hq⟩
  intro h1
  have hx0 : ¬ q ∣ x := by
    rw [← ZMod.natCast_eq_zero_iff, h1]
    exact one_ne_zero
  have hxsub : q ∣ x - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx.le, h1, Nat.cast_one, sub_self]
  have hmm := padicValNat.pow_sub_pow ho (y := 1) (x := x) hx hxsub hx0 (n := d) (by omega)
  rw [one_pow, ← show repunit x d * (x - 1) = x ^ d - 1 from geom_sum_mul_of_one_le hx.le d,
    padicValNat.mul (repunit_pos hx (by omega)).ne' (by omega)] at hmm
  have heq : padicValNat q (repunit x d) = padicValNat q d := by omega
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq).mp h
  rw [hb, padicValNat.pow, padicValNat_self, mul_one] at heq
  have hbdiv : q ^ b ∣ d := by
    rw [heq]
    exact pow_padicValNat_dvd
  exact (not_le_of_gt (length_lt_repunit hx hd))
    (hb ▸ Nat.le_of_dvd (by omega) hbdiv)

lemma repunit_dvd_pow_order {q x d E : ℕ} (hq : q.Prime) (ho : Odd q)
    (hx : 1 < x) (hd : 1 < d) (h : repunit x d ∣ q ^ E) :
    d.Prime ∧ d = orderOf (x : ZMod q) ∧ d ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hf (i : ℕ) : ((repunit x i : ℕ) : ZMod q) = ∑ j ∈ range i, (x : ZMod q) ^ j := by
    simp [repunit]
  have hr0 (i : ℕ) (hi : 1 < i) (hid : i ∣ d) : (x : ZMod q) ^ i = 1 := by
    have hzi := (ZMod.natCast_eq_zero_iff _ _).2
      (q_dvd_of_repunit_dvd hq hx hi ((repunit_dvd hx hid).trans h))
    rw [hf] at hzi
    have hg := geom_sum_mul (x : ZMod q) i
    rw [hzi, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  let s := orderOf (x : ZMod q)
  have hsd : s ∣ d := orderOf_dvd_iff_pow_eq_one.mpr (hr0 d hd dvd_rfl)
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun hz => by simp [hz, Nat.ne_of_gt (show 0 < d by omega)] at hsd)
  have hs1 : 1 < s := by
    by_contra! hle
    have hs : s = 1 := by omega
    exact repunit_dvd_not_one_mod hq ho hx hd h (orderOf_eq_one_iff.mp hs)
  obtain ⟨b, hb⟩ := hsd
  have hb1 : b = 1 := by
    by_contra hne
    have hb2 : 1 < b := by
      have hb0 : b ≠ 0 := by
        intro hz
        simp [hz] at hb
        omega
      omega
    have hh : repunit (x ^ s) b ∣ q ^ E := by
      apply dvd_trans _ h
      rw [hb, repunit_mul_length hx]
      exact dvd_mul_left _ _
    have hxx : 1 < x ^ s := one_lt_pow₀ hx hs0.ne'
    exact repunit_dvd_not_one_mod hq ho hxx hb2 hh (by
      rw [Nat.cast_pow]
      exact pow_orderOf_eq_one _)
  have hds : d = s := by simp [hb1] at hb; exact hb
  have hp : d.Prime := Nat.prime_def_lt.mpr ⟨by omega, fun r hr hdv => by
    by_contra hr1
    have hr2 : 1 < r := by
      have hr0' : r ≠ 0 := by
        intro h0
        subst r
        simp at hdv
        omega
      omega
    have hsr : s ∣ r := orderOf_dvd_iff_pow_eq_one.mpr (hr0 r hr2 hdv)
    have := Nat.le_of_dvd (show 0 < r by omega) hsr
    omega⟩
  have hne : (x : ZMod q) ≠ 0 := by
    intro hn
    have := hr0 d hd dvd_rfl
    rw [hn, zero_pow (show d ≠ 0 by omega)] at this
    exact zero_ne_one this
  refine ⟨hp, hds, ?_⟩
  rw [hds]
  apply orderOf_dvd_iff_pow_eq_one.mpr
  simpa using FiniteField.pow_card_sub_one_eq_one (x : ZMod q) hne


lemma factor_data {k q e r : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (hs : sigma 1 k = q ^ e) (hr : r ∈ k.primeFactors) :
    let d := k.factorization r + 1
    repunit r d ∣ q ^ e ∧ d.Prime ∧ d = orderOf (r : ZMod q) ∧ d ∣ q - 1 := by
  have hrd : 0 < k.factorization r := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hr))
  let d := k.factorization r + 1
  change repunit r d ∣ q ^ e ∧ d.Prime ∧ d = orderOf (r : ZMod q) ∧ d ∣ q - 1
  have hdv : repunit r d ∣ q ^ e := by
    rw [← hs, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne']
    simp only [mul_one]
    exact dvd_prod_of_mem (fun s => repunit s (k.factorization s + 1)) hr
  exact ⟨hdv, repunit_dvd_pow_order hq ho (Nat.prime_of_mem_primeFactors hr).one_lt
    (by dsimp [d]; omega) hdv⟩

lemma output_length {q e : ℕ} (hq : q.Prime) (he : 2 ≤ e)
    (h : (sigma 1 (q ^ e)).Prime) :
    (e+1).Prime ∧ Nat.Coprime (e+1) (q-1) := by
  rw [sigma_one_apply_prime_pow hq, ← repunit] at h
  have hgt := length_lt_repunit hq.one_lt (d := e+1) (by omega)
  have hodd := h.eq_two_or_odd'.resolve_left (by omega)
  have hdv : repunit q (e+1) ∣ repunit q (e+1) ^ 1 := by simp
  obtain ⟨hp, -, -⟩ := repunit_dvd_pow_order h hodd hq.one_lt (by omega) hdv
  refine ⟨hp, hp.coprime_iff_not_dvd.mpr ?_⟩
  intro hdv
  let : Fact (e+1).Prime := ⟨hp⟩
  have h1 : (q : ZMod (e+1)) = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hdv
    rw [Nat.cast_sub (show 1 ≤ q from hq.one_lt.le), Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hzero : (repunit q (e+1) : ZMod (e+1)) = 0 := by
    simp [repunit, h1]
  have hdd := (ZMod.natCast_eq_zero_iff _ _).1 hzero
  rcases h.eq_one_or_self_of_dvd _ hdd with heq | heq <;> omega



end OMA.S_oeis_a247838
