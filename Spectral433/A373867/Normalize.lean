import A373867.Height

set_option autoImplicit false
namespace Leyland
open Real OAI.NumberTheory.Beal.Cyclic

variable {A D C B x y z r g : ℕ}

lemma power_support (_hx : 1 < x) (_hy : 1 < y) (hp : Nat.Prime B)
    (hg : g ∣ x^y) (hd : B ∣ g) : B ∣ x :=
  hp.dvd_of_dvd_pow (hd.trans hg)

lemma val_power (_hx : 0 < x) (hg : 0 < g) (ha : 0 < A) (he : A*g = x^y) (p : ℕ) :
    A.factorization p + g.factorization p = y * x.factorization p := by
  have h := congrArg (fun n : ℕ => n.factorization p) he
  simpa only [Nat.factorization_mul ha.ne' hg.ne',Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using h

lemma high (hx : 1 < x) (hy : 1 < y) (hg : 0 < g) (ha : 0 < A) (hd : 0 < D)
    (hA : A*g = x^y) (hD : D*g = y^x) (hc : A.Coprime D) :
    ∀ p : ℕ, p.Prime → p ∣ A → 2 ≤ A.factorization p ∧ p ∣ x*y := by
  intro p hp h
  have hpx : p ∣ x := hp.dvd_of_dvd_pow (show p ∣ x^y by
    rw [← hA]; exact dvd_mul_of_dvd_left h _)
  have hpd : ¬p ∣ D := fun hd' => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h hd')
  refine ⟨?_,dvd_mul_of_dvd_left hpx _⟩
  have he := val_power (by omega) hg ha hA p
  have hf := val_power (by omega) hg hd hD p
  rw [Nat.factorization_eq_zero_of_not_dvd hpd,zero_add] at hf
  rw [hf] at he
  by_cases hpy : p ∣ y
  · have h₁ := dvd_mul_of_dvd_left hpx (y.factorization p)
    have h₂ := dvd_mul_of_dvd_left hpy (x.factorization p)
    rw [← he] at h₂
    exact hp.two_le.trans (Nat.le_of_dvd (hp.factorization_pos_of_dvd ha.ne' h)
      ((Nat.dvd_add_left h₁).mp h₂))
  · rw [Nat.factorization_eq_zero_of_not_dvd hpy,mul_zero,add_zero] at he
    rw [he]
    exact (show 2 ≤ y by omega).trans (Nat.le_mul_of_pos_right _
      (hp.factorization_pos_of_dvd (by omega) hpx))

lemma simple_support (hx : 1 < x) (hy : 1 < y) (hr : 2 ≤ r)
    (hg : 0 < g) (hc : 0 < C) (hd : g ∣ x^y) (hs : C*g = z^r) :
    ∀ p : ℕ, p.Prime → C.factorization p = 1 → p ∣ x*y := by
  intro p hp hp1
  by_contra h
  have hng : ¬p ∣ g := fun hpg =>
    h (dvd_mul_of_dvd_left (power_support hx hy hp hd hpg) _)
  have hz : 0 < z := by
    by_contra! h0
    rw [show z=0 by omega,zero_pow (by omega)] at hs
    exact (Nat.mul_pos hc hg).ne' hs
  have he := val_power hz hg hc hs p
  rw [hp1,Nat.factorization_eq_zero_of_not_dvd hng,add_zero] at he
  rcases Nat.eq_zero_or_pos (z.factorization p) with h0|hpos
  · simp [h0] at he
  · have := Nat.le_mul_of_pos_right r hpos
    omega

def content (x y : ℕ) := Nat.gcd (x^y) (y^x)
def total (x y : ℕ) := x^y + y^x
def normalized (x y : ℕ) := total x y / content x y

lemma pos_g (hx : 1 < x) (y : ℕ) : 0 < content x y :=
  Nat.gcd_pos_of_pos_left _ (pow_pos (by omega) _)

lemma normalized_mul (x y : ℕ) : normalized x y * content x y = total x y :=
  Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

lemma pos_C (hx : 1 < x) (y : ℕ) : 0 < normalized x y := by
  have h : 0 < normalized x y * content x y := by
    rw [normalized_mul,total]
    have hx' : 0 < x := by omega
    positivity
  exact Nat.pos_of_mul_pos_right h

lemma as_data (hx : 1 < x) (hy : 1 < y) (hr : 2 ≤ r) (hs : total x y = z^r) :
    ∃ A D, Data A D (normalized x y) (x*y) := by
  let g := content x y
  let A := x^y / g
  let D := y^x / g
  have hg : 0 < g := pos_g hx y
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hd : g ∣ x^y := Nat.gcd_dvd_left _ _
  have he : g ∣ y^x := Nat.gcd_dvd_right _ _
  have hA : A*g = x^y := Nat.div_mul_cancel hd
  have hD : D*g = y^x := Nat.div_mul_cancel he
  have ha : 0 < A := Nat.div_pos (Nat.le_of_dvd (pow_pos hx' _) hd) hg
  have hb : 0 < D := Nat.div_pos (Nat.le_of_dvd (pow_pos hy' _) he) hg
  have cop : A.Coprime D := Nat.coprime_div_gcd_div_gcd hg
  have add : A + D = normalized x y := (Nat.add_div_of_dvd_right hd).symm
  have simple := simple_support hx hy hr hg (pos_C hx y) hd ((normalized_mul x y).trans hs)
  have left := high hx hy hg ha hb hA hD cop
  have right := high hy hx hg hb ha hD hA cop.symm
  rw [mul_comm y x] at right
  rcases le_total D A with le|le
  · exact ⟨A,D,ha,hb,Nat.mul_pos hx' hy',add,cop,le,left,right,simple⟩
  · exact ⟨D,A,hb,ha,Nat.mul_pos hx' hy',(add_comm _ _).trans add,cop.symm,le,
      right,left,simple⟩

lemma height_nat (gl : Global Shape.Local) (hx : 1 < x) (hy : 1 < y)
    (hr : 2 ≤ r) (hs : total x y = z^r) :
    normalized x y ≤ 2^271 * (x*y)^38 := by
  obtain ⟨A,D,h⟩ := as_data hx hy hr hs
  have ht := height gl h
  have hB : 0 < ((x*y:ℕ):ℝ) := by exact_mod_cast h.bp
  have hC : 0 < (normalized x y:ℝ) := by exact_mod_cast h.cp
  have hl : (normalized x y:ℝ) ≤ 2^271 * ((x*y:ℕ):ℝ)^38 := by
    apply (Real.log_le_log_iff hC (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [ht,Real.log_natCast_nonneg (x*y),log_two_gt_d9]
  exact_mod_cast hl

end Leyland
#print axioms Leyland.height_nat
