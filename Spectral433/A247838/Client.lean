import A247838.Advanced
import A247838.Numeric

/-!
A247838. Integral specialization of OpenAI's Cyclic.Global Shape.Local.
The signed-point setup also draws on Alex Berish's Brocard proof, Apache-2.0.
For the two-row argument the masses at numerator and denominator primes
are accounted for separately before applying the global theorem.
-/
namespace OMA.S_oeis_a247838
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber Real

variable {p : Nat.Primes}

lemma integer_test {X : ℤ} {x : ℕ} (hx : 0 < x) (ex : X.natAbs = x) :
    JExact (X : PadicAlgCl p.val) (x.factorization p.val)
      ((x.factorization p.val : ℝ) - 1) := by
  have ne : X ≠ 0 := by omega
  rw [Nat.factorization_def x p.property, ← ex]
  exact .intCast ne

lemma test_payment {X : ℤ} {x D : ℕ} (hx : 0 < x) (ex : X.natAbs = x)
    (hs : x.factorization p.val = 0 ∨ 6 ≤ x.factorization p.val ∨ 1 ≤ D.factorization p.val) :
    six.Pays (X : PadicAlgCl p.val) (x.factorization p.val) (5/6 * (D.factorization p.val : ℝ)) := by
  have h := integer_test (p := p) hx ex
  refine ⟨Nat.cast_nonneg _, h, ?_⟩
  have fact : six.d = 6 := by norm_num [d,k,s,Shape.n,show six ≠ four by decide, show six ≠ three by decide]
  rw [fact]
  have hD0 : 0 ≤ (D.factorization p.val : ℝ) := Nat.cast_nonneg _
  by_cases hz : x.factorization p.val = 0
  · rw [hz,Nat.cast_zero] at h ⊢
    exact ((JBound.intCast X).exact h.val).mono (by linarith)
  apply h.mono
  have h1 : (1:ℝ) ≤ x.factorization p.val := by exact_mod_cast Nat.pos_of_ne_zero hz
  rcases hs.resolve_left hz with ha | hb
  · have h6 : (6:ℝ) ≤ x.factorization p.val := by exact_mod_cast ha
    linarith
  · have hD : (1:ℝ) ≤ D.factorization p.val := by exact_mod_cast hb
    linarith

lemma valuations {x y D u a : ℕ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (ha : 6 ≤ a) (hcop : x.Coprime y) (hprod : x*y = D*u^a) :
    min (x.factorization p.val) (y.factorization p.val) = 0 ∧
      (x.factorization p.val = 0 ∨ 6 ≤ x.factorization p.val ∨ 1 ≤ D.factorization p.val) ∧
      (y.factorization p.val = 0 ∨ 6 ≤ y.factorization p.val ∨ 1 ≤ D.factorization p.val) := by
  have hD : D ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    exact (Nat.mul_pos hx hy).ne' hprod
  have hm : min (x.factorization p.val) (y.factorization p.val) = 0 := by
    have h := congrArg (fun f : ℕ →₀ ℕ ↦ f p.val) (Nat.factorization_gcd hx.ne' hy.ne')
    simpa [hcop.gcd_eq_one] using h.symm
  refine ⟨hm, ?_⟩
  have hsum := congrArg (fun n : ℕ ↦ n.factorization p.val) hprod
  simp only [Nat.factorization_mul hx.ne' hy.ne', Nat.factorization_mul hD
    (pow_pos hu a).ne', Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul] at hsum
  by_cases h : u.factorization p.val = 0
  · rw [h, mul_zero] at hsum
    omega
  have hbig := ha.trans (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero h))
  omega

lemma prime_test {X Y : ℤ} {x y D u a t b : ℕ} {M j : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (ht : 0 < t)
    (ha : 6 ≤ a) (hcop : x.Coprime y) (hprod : x*y = D*u^a)
    (ex : X.natAbs = x) (ey : Y.natAbs = y) (hxy : X ≠ Y)
    (hdiv : t^b ∣ (X-Y).natAbs) (hm : M ≤ (b : ℝ)) (hj : 0 ≤ j) :
    six.FlexibleInput M j (X : PadicAlgCl p.val) (Y : PadicAlgCl p.val)
      (j * ((t^b).factorization p.val : ℝ) - 5/6 * (D.factorization p.val : ℝ)) := by
  obtain ⟨hmin,h1,h2⟩ := valuations (p := p) hx hy hu ha hcop hprod
  have hX := test_payment hx ex h1
  have hY := test_payment hy ey h2
  have hmin' : min (x.factorization p.val : ℝ) (y.factorization p.val : ℝ) = 0 := by
    exact_mod_cast hmin
  have htax : 0 ≤ 5/6 * (D.factorization p.val : ℝ) := by positivity
  by_cases h : (t^b).factorization p.val = 0
  · refine .mk (t := 0) hX hY hmin' (.inl rfl) htax ?_
    rw [h,Nat.cast_zero]
  have hv : 0 < (X-Y).natAbs := by omega
  have htV := (Nat.factorization_le_iff_dvd (pow_pos ht b).ne' hv.ne').mpr hdiv p.val
  have htV' : ((t^b).factorization p.val : ℝ) ≤ (X-Y).natAbs.factorization p.val := by
    exact_mod_cast htV
  have hb : b ≤ (t^b).factorization p.val := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h ⊢
    exact Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero (by intro h0; simp [h0] at h))
  have he := integer_test (p := p) hv rfl
  rw [Int.cast_sub] at he
  exact .mk hX hY hmin' (.inr ⟨hm.trans ((Nat.cast_le.mpr hb).trans htV'),he⟩)
    htax (sub_le_sub (mul_le_mul_of_nonneg_left htV' hj) le_rfl)

end OMA.S_oeis_a247838
