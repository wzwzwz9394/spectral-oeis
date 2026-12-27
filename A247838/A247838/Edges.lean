import A247838.Finite
namespace OMA.S_oeis_a247838
open Finset

def f7 (u : ℕ) := 6^6 + 6^5*u + 6^4*u^2 + 6^3*u^3 + 6^2*u^4 + 6*u^5 + u^6

lemma mono_f7 : Monotone f7 := by
  intro a b h
  unfold f7
  gcongr

lemma f7_at (y : ℕ) : f7 (6*y) = 6^6*repunit y 7 := by
  norm_num [repunit, f7, sum_range_succ]
  ring

set_option maxHeartbeats 1100000 in
lemma no_7_13 {x y : ℕ} (hx : 1 < x) : repunit x 13 ≠ repunit y 7 := by
  intro heq
  let k := 6*x^2+(x-1)
  obtain ⟨z,hz⟩ : ∃ z, x = z+2 := ⟨x-2,by omega⟩
  have hL : f7 k < 6^6*repunit x 13 := by
    dsimp only [k]
    rw [hz,show z+2-1=z+1 by omega]
    have eq : 6^6 * repunit (z+2) 13 = f7 (6*(z+2)^2+(z+1)) +
        (60936365 + 276177492*z + 569239341*z^2 + 699839812*z^3 + 567054387*z^4 +
        315927564*z^5 + 122428943*z^6 + 32554620*z^7 + 5679828*z^8 + 586656*z^9 +
        27216*z^10) := by
      norm_num [repunit, sum_range_succ, f7]
      ring
    rw [eq]; omega
  have hU : 6^6*repunit x 13 < f7 (k+1) := by
    dsimp only [k]
    rw [hz,show z+2-1=z+1 by omega]
    have eq : f7 (6*(z+2)^2+(z+1)+1) = 6^6 * repunit (z+2) 13 +
        (19417216 + 98863008*z + 223263504*z^2 + 297106888*z^3 + 258976092*z^4 +
        154795986*z^5 + 64328941*z^6 + 18367380*z^7 + 3450492*z^8 + 385344*z^9 +
        19440*z^10) := by
      norm_num [repunit, sum_range_succ, f7]
      ring
    rw [eq]; omega
  rw [heq, ← f7_at] at hL hU
  rcases le_or_gt (6*y) k with h | h
  · exact (not_le_of_gt hL) (mono_f7 h)
  · exact (not_le_of_gt hU) (mono_f7 h)

lemma no_3_11 {x y : ℕ} (hx : 1 < x) : repunit x 11 ≠ repunit y 3 := by
  by_cases hx60 : x < 60
  · have cert := cert11 ⟨x-2, by omega⟩
    change separated (x-2+2) 11 3 = true at cert
    rw [Nat.sub_add_cancel hx] at cert
    exact separated_sound hx cert
  intro heq
  let a := 256*x^5+128*x^4+96*x^3+80*x^2+70*x+63
  let b := 128*(2*y+1)
  have hq : b^2 + 3*128^2 = 4*128^2*repunit x 11 := by
    rw [heq]
    norm_num [repunit, sum_range_succ, b]
    ring
  have hL : a^2 < b^2 := by
    have eq : 4*128^2*repunit x 11 = a^2 + 3*128^2 +
        (12415 + 56716*x + 50556*x^2 + 42240*x^3 + 29568*x^4) := by
      norm_num [repunit, sum_range_succ, a]
      ring
    rw [← hq] at eq
    omega
  have hU : b^2 < (a+1)^2 := by
    obtain ⟨z,hz⟩ : ∃ z, x=z+60 := ⟨x-60,by omega⟩
    have eq : (a+1)^2 + 3*128^2 = 4*128^2*repunit x 11 +
        (8980479552 + 7391809504*z + 465161764*z^2 + 11355072*z^3 + 124288*z^4 +
        512*z^5) := by
      dsimp [a]
      rw [hz]
      norm_num [repunit, sum_range_succ]
      ring
    rw [← hq] at eq
    omega
  rcases le_or_gt b a with h | h
  · exact (not_le_of_gt hL) (Nat.pow_le_pow_left h _)
  · exact (not_le_of_gt hU) (Nat.pow_le_pow_left h _)

lemma no_5_19 {x q : ℕ} (hx : 1 < x) (heq : repunit x 19 = q) :
    ¬ (repunit q 5).Prime := by
  let d := x^4 + x^2 + 1 - (x^3 + x)
  have h0 : x^3 + x < x^4+x^2 := by
    exact Nat.add_lt_add (Nat.pow_lt_pow_right hx (by decide))
      (by simpa using (Nat.pow_lt_pow_right hx (by decide : 1 < 2)))
  have hd1 : 1 < d := by unfold d; omega
  have h4 : (x : ZMod d)^4 + x^2 + 1 - (x^3 + x) = 0 := by
    have h' := ZMod.natCast_self d
    unfold d at h'
    rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    exact h'
  have h5 : (x : ZMod d)^5 = -1 := by
    linear_combination ((x : ZMod d)+1) * h4
  have h10 : (x : ZMod d)^10 = 1 := by
    rw [show 10=5*2 by rfl, pow_mul, h5]; norm_num
  have hr10 : (repunit x 10 : ZMod d) = 0 := by
    rw [show 10=5*2 by rfl, repunit_mul_length hx]
    simp [repunit, geom_sum_two, h5]
  have hr20 : (repunit x 20 : ZMod d) = 0 := by
    rw [show 20=10+10 by rfl,repunit_add]
    push_cast
    rw [hr10, mul_zero, zero_add]
  have hr19 : (q : ZMod d) = x^4 := by
    have he : repunit x 20 = repunit x 19 + x^19 := sum_range_succ _ _
    rw [he, heq] at hr20
    push_cast at hr20
    rw [show 19=10+5+4 by rfl, pow_add,pow_add,h10,h5,one_mul,neg_one_mul,← sub_eq_add_neg] at hr20
    exact sub_eq_zero.mp hr20
  have hd : d ∣ repunit q 5 := by
    rw [← ZMod.natCast_eq_zero_iff]
    norm_num [repunit, sum_range_succ, hr19]
    linear_combination
      (((x : ZMod d)^4+x^3+x^2+x+1)*(x^8-x^6+x^4-x^2+1)) * h4
  have hq : d < q := by
    rw [← heq]
    have h : d < repunit x 5 := by
      unfold d
      simp [repunit, sum_range_succ]
      omega
    exact h.trans_le (repunit_mono le_rfl (by decide : 5 ≤ 19))
  have hlt : q < repunit q 5 := by
    apply lt_of_lt_of_le _ (repunit_mono le_rfl (by decide : 2 ≤ 5))
    simp [repunit, geom_sum_two]
  intro h
  rcases h.eq_one_or_self_of_dvd d hd with he | he <;> omega

end OMA.S_oeis_a247838
