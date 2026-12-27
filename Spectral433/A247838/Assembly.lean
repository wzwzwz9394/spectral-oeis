import A247838.Obstruction

/-!
A247838, the original statement reduced to two Diophantine exclusions.
The special case of odd prime square is independently proved with no hypotheses.
-/

namespace OMA.S_oeis_a247838
open Finset ArithmeticFunction

def Rep (q p n : ℕ) : Prop := p.Prime ∧ n.Prime ∧ 3 ≤ n ∧ repunit p n = q

/-- The only outstanding exponents for a repeated prime are odd and at least three. -/
def Simple (q e : ℕ) : Prop :=
  ∀ p n b : ℕ, p.Prime → n.Prime → 3 ≤ n → Odd b → 3 ≤ b → b ≤ e →
    repunit p n ≠ q ^ b

lemma even_exception {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (ha' : Even a) (hb : 0 < b) (hb' : Even b)
    (h : repunit p (a+1) = q^b) : p = 3 ∧ q = 11 ∧ repunit p (a+1) = 121 := by
  have hs : sigma 1 (p^a) = q^b := (sigma_one_apply_prime_pow hp).trans h
  have hc := OMA.OeisA008848H1.pell_classification hp ha
    (by obtain ⟨j,hj⟩ := ha'; exact ⟨p^j, by rw [hj, pow_add]⟩)
    (by obtain ⟨j,hj⟩ := hb'; exact ⟨q^j, by rw [hs,hj, pow_add]⟩)
  rw [hc, show sigma 1 81 = 121 by decide +kernel] at hs
  have hp3 : p ∣ 3^4 := by rw [show (3 : ℕ)^4 = 81 by decide, ← hc]; exact dvd_pow_self _ ha.ne'
  have hq11 : q ∣ 11^2 := by rw [show (11 : ℕ)^2 = 121 by decide, hs]; exact dvd_pow_self _ hb.ne'
  exact ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hp3),
    (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hq11),
    h.trans hs.symm⟩

lemma no_eleven {p n : ℕ} (hp : 1 < p) (hn : 3 ≤ n) :
    repunit p n ≠ 11 := by
  intro h
  by_cases hn4 : 4 ≤ n
  · have := (show 11 < repunit 2 4 by decide).trans_le (repunit_mono hp hn4)
    omega
  by_cases hp3 : 3 ≤ p
  · have := (show 11 < repunit 3 3 by decide).trans_le (repunit_mono hp3 hn)
    omega
  rw [show p = 2 by omega, show n = 3 by omega] at h
  exact (show repunit 2 3 ≠ 11 by decide) h

lemma length_two_factor {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : Odd q) (hb : 0 < b) (h : repunit p 2 = q^b) :
    p = 2 ∧ q = 3 ∧ repunit p 2 = 3 := by
  rw [repunit, geom_sum_two] at h
  have hp2 : p = 2 := by
    rcases hp.eq_two_or_odd' with h2 | hodd
    · exact h2
    exfalso
    apply (ho.pow (n := b)).not_two_dvd_nat
    rw [← h]
    exact (hodd.add_odd odd_one).two_dvd
  subst p
  have hd : q ∣ 3 := by rw [show 3 = 2+1 by rfl, h]; exact dvd_pow_self _ hb.ne'
  exact ⟨rfl, (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd, by decide⟩

lemma factor_trichotomy {k q e p : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (hs : sigma 1 k = q^e) (hsimple : Simple q e) (hp : p ∈ k.primeFactors) :
    let n := k.factorization p + 1
    (p = 2 ∧ q = 3 ∧ repunit p n = 3) ∨
    (p = 3 ∧ q = 11 ∧ repunit p n = 121) ∨
    (Rep q p n ∧ q ≠ 3 ∧ q ≠ 11) := by
  let n := k.factorization p + 1
  have hpr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨hd, hn, _, _⟩ := factor_data hk hq ho hs hp
  change repunit p n ∣ q ^ e at hd
  change n.Prime at hn
  obtain ⟨b, hbe, hb⟩ := (Nat.dvd_prime_pow hq).mp hd
  have hb0 : 0 < b := by
    by_contra! hb0
    rw [show b = 0 by omega, pow_zero] at hb
    have := (hn.one_lt.trans (length_lt_repunit hpr.one_lt hn.one_lt))
    omega
  by_cases hn2 : n = 2
  · left
    change p = 2 ∧ q = 3 ∧ repunit p n = 3
    rw [hn2] at hb ⊢
    exact length_two_factor hpr hq ho hb0 hb
  have hn3 : 3 ≤ n := by have := hn.two_le; omega
  rcases Nat.even_or_odd b with he | hodd
  · right; left
    have hno := Nat.odd_iff.mp (hn.eq_two_or_odd'.resolve_left hn2)
    change p = 3 ∧ q = 11 ∧ repunit p (k.factorization p + 1) = 121
    apply even_exception hpr hq _ _ hb0 he hb
    · unfold n at hn3; omega
    · rw [Nat.even_iff]; unfold n at hno; omega
  right; right
  have hb1 : b = 1 := by
    by_contra hb1
    have := Nat.odd_iff.mp hodd
    exact hsimple p n b hpr hn hn3 hodd (by omega) hbe hb
  rw [hb1, pow_one] at hb
  have hgt := (show 3 < repunit 2 3 by decide).trans_le (repunit_mono hpr.two_le hn3)
  exact ⟨⟨hpr, hn, hn3, hb⟩, by omega, fun h ↦ no_eleven hpr.one_lt hn3 (hb.trans h)⟩

lemma sigma_small_support {k q e p c : ℕ} (hk : 0 < k) (hq : q.Prime) (he : 2 ≤ e)
    (hs : sigma 1 k = q^e)
    (hall : ∀ r ∈ k.primeFactors, r = p ∧ repunit r (k.factorization r + 1) = c) :
    q^e = c := by
  have hgt : 1 < q^e := one_lt_pow₀ hq.one_lt (by omega)
  have hk2 : 2 ≤ k := by
    by_contra! h
    rw [show k = 1 by omega, ArithmeticFunction.sigma_one] at hs
    omega
  obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hk2
  have hmem : p ∈ k.primeFactors := (hall r hr).1 ▸ hr
  have hset : k.primeFactors = {p} := by
    ext v
    simp only [mem_singleton]
    exact ⟨fun hv ↦ (hall v hv).1, fun hv ↦ hv.symm ▸ hmem⟩
  rw [← hs, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne', hset, prod_singleton]
  simpa only [mul_one, repunit] using (hall p hmem).2

theorem representations {k q e : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (he : 2 ≤ e) (hs : sigma 1 k = q^e) (hr : (sigma 1 (q^e)).Prime)
    (hsimple : Simple q e) :
    4 ≤ e ∧ k.primeFactors.card = e ∧
      ∀ p ∈ k.primeFactors, Rep q p (k.factorization p+1) := by
  have htr := fun p hp ↦ factor_trichotomy (p := p) hk hq ho hs hsimple hp
  have hq3 : q ≠ 3 := by
    rintro rfl
    have hc : 3^e = 3 := by
      apply sigma_small_support (p := 2) hk hq he hs
      intro r h
      rcases htr r h with h1 | h2 | h3
      · exact ⟨h1.1,h1.2.2⟩
      · exact False.elim (by have := h2.2.1; omega)
      · exact False.elim (h3.2.1 rfl)
    have := Nat.pow_le_pow_right (by decide : 0 < 3) he
    omega
  have hq11 : q ≠ 11 := by
    rintro rfl
    have hc : 11^e = 121 := by
      apply sigma_small_support (p := 3) hk hq he hs
      intro r h
      rcases htr r h with h1 | h2 | h3
      · exact False.elim (by have := h1.2.1; omega)
      · exact ⟨h2.1,h2.2.2⟩
      · exact False.elim (h3.2.2 rfl)
    have he2 : e = 2 := Nat.pow_right_injective hq.two_le (by simpa using hc)
    rw [he2, sigma_one_apply_prime_pow hq] at hr
    exact (show ¬ (repunit 11 3).Prime by decide) hr
  have hall : ∀ p ∈ k.primeFactors, Rep q p (k.factorization p+1) := by
    intro p hp
    rcases htr p hp with h | h | h
    · exact False.elim (hq3 h.2.1)
    · exact False.elim (hq11 h.2.1)
    · exact h.1
  have hcard : k.primeFactors.card = e := by
    apply Nat.pow_right_injective hq.two_le
    change q ^ k.primeFactors.card = q ^ e
    rw [← hs, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne']
    simp only [mul_one]
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    exact (hall p hp).2.2.2.symm
  refine ⟨?_,hcard,hall⟩
  have hout := (output_length hq he hr).1
  have he3 : e ≠ 3 := by
    intro h
    rw [h] at hout
    exact (by decide : ¬(3+1 : ℕ).Prime) hout
  have he2 : e ≠ 2 := by
    intro h
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < k.primeFactors.card by omega)
    obtain ⟨hpr, hn, hn3, hrep⟩ := hall p hp
    rw [h, sigma_one_apply_prime_pow hq] at hr
    exact no_three hpr.one_lt hn3 (hn.eq_two_or_odd'.resolve_left (by omega)) hq hrep hr
  omega

theorem odd_square {k q : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (hs : sigma 1 k = q^2) : ¬ (sigma 1 (q^2)).Prime := by
  intro hr
  have hsimp : Simple q 2 := by intro p n b _ _ _ _ hb hb'; omega
  have := (representations hk hq ho le_rfl hs hr hsimp).1
  omega

end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.odd_square
