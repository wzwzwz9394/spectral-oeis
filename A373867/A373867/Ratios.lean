import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Jets.Peel

/-!
A373867. An application of the OpenAI cyclic comparison to a quadratic ratio.
Notation and interfaces from OAI.NumberTheory.Beal.Cyclic, Apache 2.0.
The unit factor lemma adapts OpenAI's DegreeSix.unit_factors. The numerical
test specializes the short-flag formula at frequency 2, with different weights.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean

-/

noncomputable section
set_option autoImplicit false
namespace Leyland
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

structure Data (A D C B : ℕ) : Prop where
  ap : 0 < A
  dp : 0 < D
  bp : 0 < B
  add : A + D = C
  cop : A.Coprime D
  le : D ≤ A
  heavy : ∀ p : ℕ, p.Prime → p ∣ A → 2 ≤ A.factorization p ∧ p ∣ B
  heavy' : ∀ p : ℕ, p.Prime → p ∣ D → 2 ≤ D.factorization p ∧ p ∣ B
  simple : ∀ p : ℕ, p.Prime → C.factorization p = 1 → p ∣ B

variable {A D C B : ℕ}

lemma Data.cp (h : Data A D C B) : 0 < C := h.add ▸ Nat.add_pos_left h.ap _

lemma score_hex : (18:ℝ)/25 ≤ score 2 (hex.weightLog true) 1 1 := by
  have h : (0.9646 : ℝ) ≤ exp (-(log (4/3) / 4)/2) := by
    by_contra! hn
    have hlt := pow_lt_pow_left₀ hn (exp_pos _).le (by decide : (8:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul,
      show (↑(8:ℕ):ℝ) * (-(log (4/3) / 4)/2) = -log (4/3) by norm_num; ring,
      exp_neg, exp_log (by norm_num : (0:ℝ) < 4/3)] at hlt
    norm_num at hlt
  have hq : (1.414:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h' := mul_le_mul h hq (by norm_num) (exp_pos _).le
  norm_num [score, weightLog]
  linarith only [h']

abbrev val (p : Nat.Primes) (N : ℕ) : ℝ := N.factorization p.val
abbrev w (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
abbrev w3 (p : Nat.Primes) : ℝ := if p.val = 3 then 1 else 0
def gain (A B : ℕ) (p : Nat.Primes) : ℝ := 9/25 * val p A - val p B - w p - w3 p

variable {p : Nat.Primes} {U V X Y : PadicAlgCl p.val}

lemma val_exact {N : ℕ} (hn : 0 < N) (p : Nat.Primes) :
    JExact (N : PadicAlgCl p.val) (val p N) (val p N - 1) := by
  rw [val, Nat.factorization_def _ p.property]
  exact JExact.natCast hn.ne'

lemma val_pos {N : ℕ} (hn : 0 < N) (hd : p.val ∣ N) : 1 ≤ val p N := by
  exact_mod_cast p.property.factorization_pos_of_dvd hn.ne' hd

lemma val_zero {N : ℕ} (hd : ¬p.val ∣ N) : val p N = 0 := by
  rw [val, Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero]

lemma w_bd (p : Nat.Primes) : 0 ≤ w p ∧ w p ≤ 1 := by
  unfold w; split <;> norm_num

lemma w3_bd (p : Nat.Primes) : 0 ≤ w3 p ∧ w3 p ≤ 1 := by
  unfold w3; split <;> norm_num

lemma two_at (p : Nat.Primes) : VExact p.val (↑(2:ℕ) : PadicAlgCl p.val) (w p) :=
  VExact.prime Nat.prime_two

lemma sq_jet {N : ℕ} (hn : 0 < N) (hU : U^2 = N) :
    JExact U (val p N/2) (val p N/2 - 1 - w p) := by
  have h := val_exact hn p
  rw [← hU] at h
  simpa only [Nat.cast_ofNat] using h.of_pow (two_at p)

lemma sq_unit {N : ℕ} (hn : 0 < N) (hU : U^2 = N) (ha : ¬p.val ∣ N) :
    JExact U 0 (0 - w p) := by
  have h := val_exact hn p
  rw [val_zero ha] at h
  have h' : JExact (N : PadicAlgCl p.val) 0 (0 - 0) := by
    rw [sub_zero]
    exact (JBound.natCast N).exact h.val
  rw [← hU] at h'
  simpa using h'.of_pow (two_at p)

lemma sq_int {N : ℕ} (hn : 0 < N) (hU : U^2 = N) {b : ℝ}
    (hb : 0 ≤ b) (hs : N.factorization p.val = 1 → 1 ≤ b) :
    JBound U 0 (0 - (w p + b)) := by
  by_cases hd : p.val ∣ N
  · have hv := val_pos hn hd
    apply (sq_jet hn hU).bound.mono (by linarith)
    by_cases h : N.factorization p.val = 1
    · linarith [hs h]
    · have h' : 2 ≤ val p N := by
        have ht := p.property.factorization_pos_of_dvd hn.ne' hd
        exact_mod_cast (show 2 ≤ N.factorization p.val by omega)
      linarith
  · exact (sq_unit hn hU hd).bound.mono le_rfl (by linarith)

lemma units (h : VExact p.val (X*Y) 0)
    (hx : VBound p.val X 0) (hy : VBound p.val Y 0) :
    VExact p.val X 0 ∧ VExact p.val Y 0 := by
  simp [VExact,VBound] at *
  exact ⟨hx.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hy),
    hy.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) hx)⟩

lemma unit_split {c : ℝ} (hD : VExact p.val ((U+V)*(U-V)) 0)
    (hu : JBound U 0 (0-c)) (hv : JBound V 0 (0-c)) :
    JExact (U+V) 0 (0-c) ∧ JExact (U-V) 0 (0-c) := by
  have h₁ := hu.add hv
  have h₂ := hu.sub hv
  obtain ⟨a,b⟩ := units hD h₁.val h₂.val
  exact ⟨h₁.exact a,h₂.exact b⟩

lemma inactive_jet {m t g : ℝ} (h : JExact X m (m-t)) (ht : 0 ≤ t)
    (hg : g ≤ -w3 p/2 - t) : Local hex p 2 X g := by
  apply Local.inactive h ht
  change g ≤ min (-(w3 p / 2)) (w3 p / 2 - w3 p - t + |m| / 3)
  exact le_min (by linarith) (by linarith [abs_nonneg m])

lemma active_jet {g a : ℝ} (h : JBound (X-1) (a/2) (a/2-1))
    (hu : JExact X 0 (0-w p)) (ha : 2 ≤ a) (hi : a < 5 → a ≤ 4)
    (hg : g ≤ 9/25 * a - 1 - w p - w3 p) : Local hex p 2 X g := by
  by_cases hs : a/2 < 1 + 3/2*w3 p
  · have h3 : w3 p = 1 := by
      by_cases h3 : p.val = 3
      · simp [w3,h3]
      · have := show w3 p = 0 by simp [w3,h3]
        linarith
    exact inactive_jet hu (w_bd p).1 (by linarith [hi (by linarith)])
  · push Not at hs
    apply Local.scaled (s:=hex) true (a/2-1-3/2*w3 p) 1 (18/25) h
    · change w3 p / 2 < a/2 - w3 p
      linarith
    · linarith
    · norm_num
    · norm_num
    · change _ ≤ a/2 - w3 p + w3 p/2 - 2*(w3 p/2)
      linarith
    · change _ ≤ a/2 - w3 p + w3 p/2 - 2*(w3 p/2) - 1
      linarith
    · exact score_hex
    · change g ≤ 2*(w3 p/2)+_
      linarith [(w_bd p).1,(w3_bd p).1]

end Leyland
