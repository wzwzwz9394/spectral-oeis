import A247838.Assembly

/-!
Conditional arithmetic consequences. None of the inputs below are declared as axioms.
See Proof.md for their mathematical justification and the exact source statements.
-/
namespace OMA.S_oeis_a247838

/-- A natural-number special case of the cyclic height estimate, with either sign. -/
def Height : Prop :=
  ∀ X Y H D u a t b : ℕ, 0 < X → 0 < Y → X.Coprime Y → X ≤ H → Y ≤ H →
    10^15 ≤ H → u.Prime → t.Prime → 26 ≤ a → 3 ≤ b →
    X * Y = D * u^a → (t^b ∣ X+Y ∨ (X < Y ∧ t^b ∣ Y-X)) →
    (t^b)^6 < 10^40 * H^5 * D^15

/-- Much weaker than Lemma 3 in Bugeaud–Mihăilescu (2007). -/
def SmallPowers : Prop :=
  ∀ p n q b : ℕ, p.Prime → n.Prime → 3 ≤ n → q.Prime → Odd b → 3 ≤ b →
    repunit p n = q^b → 100 ≤ p ∧ 26 ≤ n

/-- Weak consequence of Theorem 3 and Theorem 4 (5) in Bennett–Garbuz–Marten. -/
def SmallPairs : Prop :=
  ∀ x y m n q : ℕ, q.Prime → Rep q x m → Rep q y n → x < y → n < m →
    5 ≤ n → 50 < m ∧ 10^4 ≤ y

theorem simple_of_height (hh : Height) (hsmall : SmallPowers) {q e : ℕ}
    (hq : q.Prime) : Simple q e := by
  intro p n b hp hn hn3 ho hb _ heq
  obtain ⟨hp100,hn26⟩ := hsmall p n q b hp hn hn3 hq ho hb heq
  have hlarge : 10^15 ≤ p^n :=
    (show (10:ℕ)^15 ≤ 100^26 by decide).trans
      ((Nat.pow_le_pow_left hp100 _).trans (Nat.pow_le_pow_right hp.pos hn26))
  have hd : q^b ∣ p^n - 1 := by
    rw [← heq, ← geom_sum_mul_of_one_le hp.one_lt.le]
    exact dvd_mul_right _ _
  have h := hh 1 (p^n) (p^n) 1 p n q b (by decide) (by omega) (by simp)
    (by omega) le_rfl hlarge hp hq hn26 hb rfl (.inr ⟨by omega,hd⟩)
  have hpow := pred_pow_lt hp.one_lt (show 1 < n by omega)
  rw [heq] at hpow
  have hlow : 10^40 ≤ p^(n-6) :=
    (show (10:ℕ)^40 ≤ 100^20 by decide).trans
      ((Nat.pow_le_pow_left hp100 _).trans (Nat.pow_le_pow_right hp.pos (by omega)))
  apply (not_le_of_gt h)
  calc
    _ = 10^40 * (p^n)^5 := by simp
    _ ≤ p^(n-6) * (p^n)^5 := Nat.mul_le_mul_right _ hlow
    _ = (p^(n-1))^6 := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left hpow.le _

lemma reversed_lengths {q x y m n : ℕ} (hx : Rep q x m) (hy : Rep q y n) (hxy : x < y) :
    n < m := by
  by_contra! hmn
  have h := (repunit_lt_base hxy hx.2.1.one_lt).trans_le (repunit_mono (le_refl y) hmn)
  rw [hx.2.2.2, hy.2.2.2] at h
  exact lt_irrefl _ h

lemma pair_coefficients {q x y m n : ℕ} (hx : Rep q x m) (hy : Rep q y n)
    (hxy : x < y) :
    ∃ c a d : ℕ, 0 < c ∧ 0 < a ∧ c < y ∧ a < x ∧ d < y ∧
      c.Coprime (a * y^n) ∧ c + a * y^n = d * x^m := by
  have hx1 := hx.1.one_lt
  have hy1 := hy.1.one_lt
  let g := (x-1).gcd (y-1)
  let a := (x-1) / g
  let d := (y-1) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have ha : a*g = x-1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd : d*g = y-1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at ha; omega)
  have had : a < d := Nat.lt_of_mul_lt_mul_right (by rw [ha,hd]; omega : a*g < d*g)
  have hax : a < x := (Nat.div_le_self (x-1) g).trans_lt (by omega)
  have hdy : d < y := (Nat.div_le_self (y-1) g).trans_lt (by omega)
  have hcy : d - a < y := by omega
  refine ⟨d-a,a,d,by omega,ha0,hcy,hax,hdy,?_,?_⟩
  · apply Nat.Coprime.mul_right
    · exact (Nat.coprime_sub_self_left had.le).mpr (Nat.coprime_div_gcd_div_gcd hg).symm
    · apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      exact hy.1.coprime_iff_not_dvd.mpr (fun h ↦ not_le_of_gt hcy (Nat.le_of_dvd (by omega) h))
  · have hxm := repunit_identity (n := m) hx1
    have hyn := repunit_identity (n := n) hy1
    rw [hx.2.2.2, ← ha] at hxm
    rw [hy.2.2.2, ← hd] at hyn
    rw [← hxm, ← hyn]
    calc
      _ = (d-a + a) + d * (q * (a * g)) := by ring
      _ = _ := by rw [Nat.sub_add_cancel had.le]; ring

lemma pair_size {q x y m n : ℕ} (hx : Rep q x m) (hy : Rep q y n)
    (hxy : x < y) (hn : 50 < n) (hy4 : 10^4 ≤ y) :
    10^40 * (x*y)^20 < q ∧ 10^15 ≤ q*(x*y) := by
  have hr : y^(n-1) < q := by
    rw [← hy.2.2.2]
    exact pred_pow_lt hy.1.one_lt hy.2.1.one_lt
  have h10 : 10^40 ≤ y^10 := (show (10:ℕ)^40 ≤ (10^4)^10 by decide).trans
    (Nat.pow_le_pow_left hy4 10)
  have hxy' : x*y ≤ y^2 := by rw [sq]; exact Nat.mul_le_mul_right y hxy.le
  have hlt : 10^40 * (x*y)^20 < q := calc
    _ ≤ y^10 * (y^2)^20 := Nat.mul_le_mul h10 (Nat.pow_le_pow_left hxy' _)
    _ = y^50 := by rw [← pow_mul, ← pow_add]
    _ ≤ y^(n-1) := Nat.pow_le_pow_right hy.1.pos (by omega)
    _ < q := hr
  have hp := Nat.mul_pos hx.1.pos hy.1.pos
  refine ⟨hlt, ?_⟩
  calc
    _ ≤ (10:ℕ)^40 := by decide
    _ ≤ 10^40 * (x*y)^20 := Nat.le_mul_of_pos_right _ (pow_pos hp _)
    _ ≤ q := hlt.le
    _ ≤ _ := Nat.le_mul_of_pos_right _ hp

lemma no_long_pair (hh : Height) {q x y m n : ℕ} (hq : q.Prime)
    (hx : Rep q x m) (hy : Rep q y n) (hxy : x < y)
    (hn : 50 < n) (hy4 : 10^4 ≤ y) : False := by
  have hm := hx.2.2.1
  obtain ⟨hsize, hlarge⟩ := pair_size hx hy hxy hn hy4
  obtain ⟨c,a,d,hc,ha,hcy,hax,hdy,hcop,heq⟩ := pair_coefficients hx hy hxy
  have hxm := repunit_identity (n := m) hx.1.one_lt
  rw [hx.2.2.2] at hxm
  have hx1 := hx.1.one_lt
  have hq1 := hq.one_lt
  have hlow : q ≤ x^m :=
    (Nat.le_mul_of_pos_right q (show 0 < x-1 by omega)).trans (by omega)
  have hup : x^m ≤ q * x := by
    rw [← hxm, Nat.mul_sub, mul_one]
    have := Nat.le_mul_of_pos_right q hx.1.pos
    omega
  have hbig : d * x^m ≤ q * (x*y) := calc
    _ ≤ y * (q*x) := Nat.mul_le_mul hdy.le hup
    _ = _ := by ring
  have h1 : c ≤ q*(x*y) := by omega
  have h2 : a*y^n ≤ q*(x*y) := by omega
  have h := hh c (a*y^n) (q*(x*y)) (c*a) y n x m hc
    (Nat.mul_pos ha (pow_pos hy.1.pos _)) hcop h1 h2 hlarge hy.1 hx.1
    (by omega) hm (by ring) (.inl (heq.symm ▸ dvd_mul_left _ _))
  have hD : c*a ≤ x*y := by rw [mul_comm]; exact Nat.mul_le_mul hax.le hcy.le
  apply (not_le_of_gt h)
  calc
    _ ≤ 10^40 * (q*(x*y))^5 * (x*y)^15 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)
    _ = (10^40 * (x*y)^20) * q^5 := by ring
    _ ≤ q * q^5 := Nat.mul_le_mul_right _ hsize.le
    _ = q^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hlow _

end OMA.S_oeis_a247838
