import A373867.Rows
import A373867.Tail

set_option autoImplicit false
namespace Leyland.Verify
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {x y b r u v d k : ℕ}

lemma band_get {a len : ℕ} (h : band a len = true) (hy : a < y) (hyl : y ≤ a + len) :
    row y = true := by
  have he : row (a+(y-a)) = true := upto_get (P:=fun i => row (a+i)) (k:=len) h (by omega : 0 < y-a) (by omega)
  rwa [Nat.add_sub_of_le hy.le] at he

lemma block_get (h : block d y = true) (hu : 0 < u) (hd : u < y/d)
    (hf : u ≤ cut y) (hc : Nat.gcd u (y/d) = 1) : pair (u*d) y = true := by
  have hit := upto_get h hu (le_min hf (show u ≤ y/d-1 by omega))
  simpa only [hc,ite_true] using hit

lemma row_block (h : row y = true) (hy : y < 1152) (hyp : 0 < y) (hd : 0 < d) (hdy : d ∣ y) :
    block d y = true := by
  have hu := (Bool.and_eq_true_iff.mp h).2
  by_cases hb : d ≤ 33
  · have hit := upto_get hu hd hb
    rw [ite_eq_left (Nat.mod_eq_zero_of_dvd hdy)] at hit
    exact (Bool.and_eq_true_iff.mp hit).1
  · let v := y/d
    have he : v*d = y := Nat.div_mul_cancel hdy
    have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hyp hdy) hd
    have hvb : v ≤ 33 := by
      by_contra! h
      have := Nat.mul_le_mul (show 34 ≤ v by omega) (show 34 ≤ d by omega)
      omega
    have hvy : v ∣ y := ⟨d,he.symm⟩
    have hit := upto_get hu hv hvb
    rw [ite_eq_left (Nat.mod_eq_zero_of_dvd hvy)] at hit
    have eq : y/v = d := by
      conv => lhs; arg 1; rw [← he]
      exact Nat.mul_div_cancel_left _ hv
    rw [eq] at hit
    exact (Bool.and_eq_true_iff.mp hit).2

lemma pair_get (h : row y = true) (hx : 1 < x) (hxy : x < y) (hy : y < 1152)
    (hc : normalized x y ≤ 2^271 * (x*y)^38) : pair x y = true := by
  let d := Nat.gcd x y
  let u := x/d
  let v := y/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdx : d ∣ x := Nat.gcd_dvd_left _ _
  have hdy : d ∣ y := Nat.gcd_dvd_right _ _
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) hdx) hd
  have hv : u < v := (Nat.div_lt_div_right hd.ne' hdy).mpr hxy
  have hcut : u ≤ cut y := by
    by_cases he : y ≤ 160
    · rw [cut,ite_eq_left he]
      exact (Nat.div_le_self _ _).trans hxy.le
    have hc' := (Bool.and_eq_true_iff.mp h).1
    simp only [he,decide_false,Bool.false_or,decide_eq_true_eq] at hc'
    by_contra! hlt
    have h₀ : u^y ≤ 2^271*(y*y)^38 :=
      (reduced_le hx hxy).trans (hc.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hxy.le) _)))
    exact hc'.not_ge ((Nat.pow_le_pow_left hlt _).trans h₀)
  have hit := block_get (row_block h hy (by omega) hd hdy) hu hv hcut
    (Nat.coprime_div_gcd_div_gcd hd).gcd_eq_one
  exact (show u*d = x from Nat.div_mul_cancel hdx) ▸ hit

lemma solve (gl : Global Shape.Local)
    (all : ∀ y : ℕ, 0 < y → y < 1152 → row y = true)
    (hx : 1 < x) (hxy : x < y)
    (hr : 2 ≤ r) (hs : total x y = b^r) :
    (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6) := by
  have hc := height_nat gl hx (hx.trans hxy) hr hs
  have hy := bound_y hx hxy hc
  have h := pair_get (all y (by omega) hy) hx hxy hy hc
  have hn : total x y ≤ 2^271*(x*y)^38*content x y := by
    rw [← normalized_mul]
    exact Nat.mul_le_mul_right _ hc
  unfold total content at hn
  by_cases hcase : x = 2 ∧ (y = 4 ∨ y = 6)
  · omega
  have hit : rejects (total x y) = true := by
    simpa only [total,pair,ite_eq_right (not_le.mpr hx),ite_eq_right hcase,ite_eq_right (not_lt.mpr hn)] using h
  have ht : 1 < total x y :=
    (Nat.one_lt_pow (by omega : y ≠ 0) hx).trans_le (Nat.le_add_right ..)
  exact (rejects_sound ht hr hit hs).elim

end Leyland.Verify
#print axioms Leyland.Verify.solve
