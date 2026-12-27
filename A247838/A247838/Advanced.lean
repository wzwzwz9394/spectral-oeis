import A247838.Height

/-!
A stronger reduction that eliminates the Goormaghtigh-small-parameters input.
The two growth rates come from the same six-sheet estimate in Appendix B of Proof.md.
-/
namespace OMA.S_oeis_a247838

def CyclicEstimate : Prop :=
  ∀ X Y H D u a t b : ℕ, 0 < X → 0 < Y → X.Coprime Y → X ≤ H → Y ≤ H →
    2^36 ≤ H → u.Prime → t.Prime → 6 ≤ a → 3 ≤ b →
    X * Y = D * u^a → (t^b ∣ X+Y ∨ (X < Y ∧ t^b ∣ Y-X)) →
    (t^b)^(if 12 ≤ b then 55 else 48) < 41^120 * H^40 * D^100

def Residual : Prop :=
  ∀ p n q b : ℕ, p.Prime → n.Prime → 3 ≤ n → q.Prime → Odd b → 3 ≤ b →
    repunit p n = q^b → 41^15 ≤ p^(n-6)

lemma simple_of_cyclic (hh : CyclicEstimate) (hsmall : Residual) {q e : ℕ}
    (hq : q.Prime) : Simple q e := by
  intro p n b hp hn hn3 ho hb _ heq
  have hlow := hsmall p n q b hp hn hn3 hq ho hb heq
  have hn6 : 6 ≤ n := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le, pow_zero] at hlow
    exact (by decide : ¬ (41:ℕ)^15 ≤ 1) hlow
  have hlarge : 2^36 ≤ p^n := (show (2:ℕ)^36 ≤ 41^15 by decide).trans
    (hlow.trans (Nat.pow_le_pow_right hp.pos (by omega)))
  have hd : q^b ∣ p^n - 1 := by
    rw [← heq, ← geom_sum_mul_of_one_le hp.one_lt.le]
    exact dvd_mul_right _ _
  have h := hh 1 (p^n) (p^n) 1 p n q b (by decide) (by omega) (by simp)
    (by omega) le_rfl hlarge hp hq hn6 hb rfl (.inr ⟨by omega,hd⟩)
  have hpow := pred_pow_lt hp.one_lt (show 1 < n by omega)
  rw [heq] at hpow
  apply (not_le_of_gt h)
  calc
    _ = 41^120 * (p^n)^40 := by simp
    _ ≤ (p^(n-6))^8 * (p^n)^40 := by
      apply Nat.mul_le_mul_right
      exact (show (41:ℕ)^120 ≤ (41^15)^8 by decide).trans (Nat.pow_le_pow_left hlow 8)
    _ = (p^(n-1))^48 := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    _ ≤ (q^b)^48 := Nat.pow_le_pow_left hpow.le _
    _ ≤ _ := Nat.pow_le_pow_right (pow_pos hq.pos _) (by split <;> decide)

lemma factor_coefficients {q x y m n T : ℕ} (hx : Rep q x m) (hy : Rep q y n)
    (hxy : x < y) (hTx : T ∣ x-1) (hTy : T ∣ y-1) :
    ∃ c a d : ℕ, 0 < c ∧ 0 < a ∧ 0 < d ∧ T*c ≤ y ∧ T*a ≤ x ∧ T*d ≤ y ∧
      c.Coprime (a * y^n) ∧ c + a * y^n = d * x^m := by
  have hx1 := hx.1.one_lt
  have hy1 := hy.1.one_lt
  let g := (x-1).gcd (y-1)
  let a := (x-1) / g
  let d := (y-1) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hT : T ≤ g := Nat.le_of_dvd hg (Nat.dvd_gcd hTx hTy)
  have ha : a*g = x-1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd : d*g = y-1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at ha; omega)
  have had : a < d := Nat.lt_of_mul_lt_mul_right (by rw [ha,hd]; omega : a*g < d*g)
  have hax : T*a ≤ x := by rw [mul_comm]; exact (Nat.mul_le_mul_left a hT).trans (by omega)
  have hdy : T*d ≤ y := by rw [mul_comm]; exact (Nat.mul_le_mul_left d hT).trans (by omega)
  have hcy : d - a < y := by have hd' : d ≤ y-1 := Nat.div_le_self (y-1) g; omega
  refine ⟨d-a,a,d,by omega,ha0,by omega,(Nat.mul_le_mul_left T (Nat.sub_le d a)).trans hdy,
    hax,hdy,?_,?_⟩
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

lemma strong_bound (hh : CyclicEstimate) {X Y D u a t b : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hcop : X.Coprime Y) (hlarge : 2^36 ≤ X+Y)
    (hu : u.Prime) (ht : t.Prime) (ha : 17 ≤ a) (hb : 23 ≤ b)
    (hprod : X * Y = D * u^a) (hd : t^b ∣ X+Y) :
    (t^b)^11 < 41^24 * (X+Y)^8 * D^20 := by
  have h := hh X Y (X+Y) D u a t b hX hY hcop (by omega) (by omega) hlarge hu ht
    (by omega) (by omega) hprod (.inl hd)
  rw [if_pos (show 12 ≤ b by omega)] at h
  by_contra! he
  have h' := Nat.pow_le_pow_left he 5
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h'
  exact not_le_of_gt h h'

lemma pair_cap (hh : CyclicEstimate) {q x y m n T : ℕ}
    (hx : Rep q x m) (hy : Rep q y n) (hxy : x < y)
    (hn : 17 ≤ n) (hm : 23 ≤ m) (hM : 2^36 ≤ x^m)
    (hT : 0 < T) (hTx : T ∣ x-1) (hTy : T ∣ y-1) :
    x^(m*5-80)*T^192 < 41^96 := by
  obtain ⟨c,a,d,hc,ha,hd,hcy,hax,hdy,hcop,heq⟩ := factor_coefficients hx hy hxy hTx hTy
  have hlarge : 2^36 ≤ c+a*y^n := by rw [heq]; exact hM.trans (Nat.le_mul_of_pos_left _ hd)
  have h := strong_bound (X := c) (Y := a*y^n) (D := c*a) (b := m) hh hc
    (Nat.mul_pos ha (pow_pos hy.1.pos _)) hcop hlarge hy.1 hx.1 hn hm (by ring)
    (heq.symm ▸ dvd_mul_left _ _)
  rw [heq] at h
  let M := x^m
  have h1 : M^3 * T^48 < 41^24 * y^28 * x^20 := by
    apply Nat.lt_of_mul_lt_mul_right (a := M^8)
    calc
      _ = M^11 * T^48 := by ring
      _ < (41^24 * (d*M)^8 * (c*a)^20) * T^48 :=
        Nat.mul_lt_mul_of_pos_right h (pow_pos hT _)
      _ = 41^24 * (T*d*M)^8 * (T*c*(T*a))^20 := by ring
      _ ≤ 41^24 * (y*M)^8 * (y*x)^20 := by gcongr
      _ = _ := by ring
  have h2 : y^16 ≤ M := by
    have hyq : y^(n-1) < q := by rw [← hy.2.2.2]; exact pred_pow_lt hy.1.one_lt hy.2.1.one_lt
    have hxm := repunit_identity (n := m) hx.1.one_lt
    rw [hx.2.2.2] at hxm
    have hx1 := hx.1.one_lt
    have hq : q ≤ x^m := (Nat.le_mul_of_pos_right q (show 0 < x-1 by omega)).trans (by omega)
    exact (Nat.pow_le_pow_right hy.1.pos (by omega : 16 ≤ n-1)).trans (hyq.le.trans hq)
  have h3 : M^5*T^192 < 41^96*x^80 := by
    apply Nat.lt_of_mul_lt_mul_right (a := M^7)
    calc
      _ = (M^3 * T^48)^4 := by ring
      _ < (41^24 * y^28 * x^20)^4 := Nat.pow_lt_pow_left h1 (by decide)
      _ = 41^96*x^80 * (y^16)^7 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 7)
  apply Nat.lt_of_mul_lt_mul_right (a := x^80)
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega : 80 ≤ m*5), pow_mul]
  exact h3

end OMA.S_oeis_a247838
