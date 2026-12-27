import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An elementary reduction of the shifted factorial equation for A068869.
The prime case also appears in Value-DD's LTS reduction at
https://github.com/lefttosolve2/open-math-agents/pull/64270.
-/

namespace ShiftFactorial

/-- For a composite n ≥ 6, 2n divides the factorial just before n. -/
lemma composite_dvd {n : ℕ} (hn : 6 ≤ n) (hc : ¬ n.Prime) :
    2 * n ∣ (n - 1).factorial := by
  obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hc
  have split : ∃ a b : ℕ, 2 ≤ a ∧ 3 ≤ b ∧ a*b = n := by
    have a2 : 2 ≤ a := by
      by_contra! h
      have := Nat.mul_le_mul_right b (show a ≤ 1 by omega)
      omega
    have b2 : 2 ≤ b := by
      by_contra! h
      have := Nat.mul_le_mul_left a (show b ≤ 1 by omega)
      omega
    by_cases ge : 3 ≤ b
    · exact ⟨a,b,a2,ge,he⟩
    have : b = 2 := by omega
    rw [this] at he
    exact ⟨b,a,b2,by omega,by rw [Nat.mul_comm, this, he]⟩
  obtain ⟨c,d,hc',hd,hcd⟩ := split
  have hsum : c+d ≤ n-1 := by
    have aux : c+d+1 ≤ n := by nlinarith
    omega
  have dc := Nat.dvd_factorial (by omega : 0 < c) (le_refl c)
  have dd : 2*d ∣ d.factorial := by
    rw [mul_comm, ← Nat.mul_factorial_pred (by omega : d ≠ 0)]
    exact Nat.mul_dvd_mul_left d (Nat.dvd_factorial (by decide) (by omega))
  have h : c * (2*d) ∣ (n - 1).factorial :=
    (Nat.mul_dvd_mul dc dd).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add c d).trans
        (Nat.factorial_dvd_factorial hsum))
  rwa [mul_left_comm, hcd] at h

lemma prime_contra {n m : ℕ} (hp : n.Prime) (he : n.factorial + n^2 = m^2) : False := by
  have d : n ∣ m^2 := he ▸ dvd_add (Nat.dvd_factorial hp.pos le_rfl)
    (dvd_pow_self n (by decide : 2 ≠ 0))
  obtain ⟨b,hb⟩ := hp.dvd_of_dvd_pow d
  have eq : n * ((n-1).factorial + n) = n * (n*b^2) := by
    rw [mul_add, Nat.mul_factorial_pred hp.ne_zero, ← sq, he,hb]
    ring
  have hd : n ∣ (n-1).factorial + n :=
    ⟨b^2, Nat.eq_of_mul_eq_mul_left hp.pos eq⟩
  have := hp.dvd_factorial.mp ((Nat.dvd_add_left (dvd_refl _)).mp hd)
  have := hp.pos
  omega

/-- The even quotient after removing n² forces the square root divided by n to be odd. -/
theorem split {n m : ℕ} (hn : 6 ≤ n) (he : n.factorial + n^2 = m^2) :
    ∃ U V : ℕ, 0 < V ∧ U = V + 1 ∧ 4 * n^2 * (U*V) = n.factorial := by
  have np : ¬ n.Prime := fun hp ↦ prime_contra hp he
  obtain ⟨q,hq⟩ := composite_dvd hn np
  have hfac : n.factorial = n^2 * (2*q) := by
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0),hq]
    ring
  have hmn : m^2 = n^2 * (2*q+1) := by rw [← he,hfac]; ring
  obtain ⟨y,hy⟩ : n ∣ m := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_, hmn⟩
  rw [hy,mul_pow] at hmn
  have hn0 : 0 < n := by omega
  have hsq := Nat.eq_of_mul_eq_mul_left (pow_pos hn0 2) hmn
  have hyodd : Odd y := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨z,hz⟩
    rw [hz, show (z+z)^2 = 4*(z*z) by ring] at hsq
    omega
  obtain ⟨v,hv⟩ := hyodd
  rw [hv,show (2*v+1)^2 = 4*((v+1)*v)+1 by ring] at hsq
  have hrv : 4 * ((v+1)*v) = 2*q := by omega
  have pos : 0 < v := by
    by_contra! hz
    have : v = 0 := by omega
    rw [← hrv, this] at hfac
    exact n.factorial_ne_zero (by simpa using hfac)
  refine ⟨v+1,v,pos,rfl,?_⟩
  rw [hfac,← hrv]
  ring

end ShiftFactorial
