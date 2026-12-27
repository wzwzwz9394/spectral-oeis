import Mathlib

/-!
Elementary extraction in the Eisenstein ring for the prime-base length-three
case. The small vector comes from a square grid modulo q. No unique
factorization instance or imported Diophantine theorem is used.
-/
namespace Hex247838
open QuadraticAlgebra

abbrev E := QuadraticAlgebra ℤ (-1) 1
def omegaE : E := ⟨0,1⟩
def Hit (p q : ℕ) (w : E) : Prop := (w.re : ZMod q) = p * (w.im : ZMod q)

lemma small_sqrt {q : ℕ} (h : q.Prime) : q.sqrt^2 < q := by
  have hl := Nat.sqrt_le q
  rw [← pow_two] at hl
  apply lt_of_le_of_ne hl
  intro he
  rw [pow_two] at he
  have hd : q.sqrt ∣ q := ⟨_,he.symm⟩
  have := (h.eq_one_or_self_of_dvd _ hd).resolve_right (Nat.sqrt_lt_self h.one_lt).ne
  rw [this,one_mul] at he
  exact h.ne_one he.symm

lemma never_two (x y : ℤ) : (x*x+x*y+y*y : ℤ) % 4 ≠ 2 := by
  have hc : ∀ i j : Fin 4, (i.val*i.val+i.val*j.val+j.val*j.val)%4 ≠ 2 := by decide
  have h := hc ⟨(x%4).toNat,by omega⟩ ⟨(y%4).toNat,by omega⟩
  dsimp only at h
  have h' : (↑(x%4).toNat*↑(x%4).toNat + ↑(x%4).toNat*↑(y%4).toNat +
      ↑(y%4).toNat*↑(y%4).toNat : ℤ)%4 ≠ 2 := by exact_mod_cast h
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h'
  simpa only [Int.add_emod,Int.mul_emod,Int.emod_emod] using h'

lemma norm_hit {p q : ℕ} (hp : (p : ZMod q)^2+p+1=0) (w : E) :
    (w.norm : ZMod q) =
    ((w.re : ZMod q) - p*w.im)*((w.re : ZMod q) + (p+1)*w.im) := by
  rw [norm_def]
  push_cast
  linear_combination (w.im : ZMod q)^2 * hp

lemma small_vector {p q : ℕ} (hq : q.Prime) (ho : Odd q)
    (hp : (p : ZMod q)^2+p+1=0) : ∃ w : E, Hit p q w ∧ w.norm = q := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let m := q.sqrt
  let f : Fin (m+1) × Fin (m+1) → ZMod q := fun t ↦ t.1.val - p*t.2.val
  have hc : Fintype.card (ZMod q) < Fintype.card (Fin (m+1) × Fin (m+1)) := by
    simpa [Fintype.card_prod,ZMod.card,m] using Nat.lt_succ_sqrt q
  obtain ⟨a,b,hab,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  let w : E := ⟨x,y⟩
  have hh : Hit p q w := by
    unfold Hit
    change (x : ZMod q) = p*(y : ZMod q)
    unfold x y
    push_cast
    unfold f at hf
    linear_combination hf
  have hd : (q:ℤ) ∣ w.norm := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,norm_hit hp,show (w.re:ZMod q)=_ from hh]
    ring
  have hnorm : w.norm = x*x+x*y+y*y := by simp [w,norm_def]
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    unfold x y at h
    exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hpos : 0 < w.norm := by
    rw [hnorm]
    rcases hne with h|h
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg (x+y),sq_nonneg y]
    · nlinarith only [sq_pos_of_ne_zero h,sq_nonneg (x+y),sq_nonneg x]
  have hx : x^2 ≤ (m:ℤ)^2 := by
    have h1 : 0 ≤ (m:ℤ) - x := by unfold x; omega
    have h2 : 0 ≤ (m:ℤ) + x := by unfold x; omega
    nlinarith only [mul_nonneg h1 h2]
  have hy : y^2 ≤ (m:ℤ)^2 := by
    have h1 : 0 ≤ (m:ℤ) - y := by unfold y; omega
    have h2 : 0 ≤ (m:ℤ) + y := by unfold y; omega
    nlinarith only [mul_nonneg h1 h2]
  have hm : (m:ℤ)^2 < (q:ℤ) := by exact_mod_cast small_sqrt hq
  have hlim : w.norm < 3*q := by
    rw [hnorm]
    nlinarith only [hx,hy,hm,sq_nonneg (x-y)]
  obtain ⟨k,hk⟩ := hd
  have hq' : 0 < (q:ℤ) := by exact_mod_cast hq.pos
  have hk0 : 0 < k := by
    by_contra! h
    exact not_le_of_gt hpos (hk.trans_le (mul_nonpos_of_nonneg_of_nonpos hq'.le h))
  have hk3 : k < 3 := by
    by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_left h hq'.le,hk,hlim]
  refine ⟨w,hh,?_⟩
  have h2 := never_two x y
  rw [← hnorm,hk] at h2
  rw [hk]
  have hodd := Nat.odd_iff.mp ho
  rcases (by omega : k=1 ∨ k=2) with rfl|rfl <;> omega

lemma divide {p q : ℕ} (hq : q.Prime) (hp : (p : ZMod q)^2+p+1=0)
    {a z : E} (ha : Hit p q a) (hn : a.norm = q) (hz : Hit p q z) : a ∣ z := by
  have h1 : (q:ℤ) ∣ (a.re+a.im)*z.re + a.im*z.im := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    unfold Hit at ha hz
    rw [ha,hz]
    linear_combination (a.im:ZMod q)*z.im*hp
  have h2 : (q:ℤ) ∣ a.re*z.im - a.im*z.re := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    unfold Hit at ha hz
    rw [ha,hz]
    ring
  obtain ⟨m,hm⟩ := h1
  obtain ⟨n,hn'⟩ := h2
  have hq0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  simp [norm_def] at hn
  refine ⟨⟨m,n⟩,?_⟩
  ext
  · simp
    apply mul_left_cancel₀ hq0
    linear_combination a.re*hm - a.im*hn' - z.re*hn
  · simp
    apply mul_left_cancel₀ hq0
    linear_combination a.im*hm + (a.re + a.im)*hn' - z.im*hn

lemma conjugate_eval {p q : ℕ} (hp : (p : ZMod q)^2+p+1=0) (z w : E) :
    ((z*w).re:ZMod q)+(p+1)*(z*w).im =
      ((z.re : ZMod q)+(p+1)*z.im)*((w.re : ZMod q)+(p+1)*w.im) := by
  simp
  linear_combination -(z.im:ZMod q)*w.im*hp

def target (p : ℕ) : E := ⟨p,1⟩

lemma also_hit {p q : ℕ} (hq : q.Prime) (hql : 3 < q) (hp : (p : ZMod q)^2+p+1=0)
    {z : E} (hz : z ∣ target p) (hd : (q:ℤ) ∣ z.norm) : Hit p q z := by
  let : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,norm_hit hp,mul_eq_zero] at hd
  rcases hd with h|h
  · exact sub_eq_zero.mp h
  obtain ⟨u,hu⟩ := hz
  have h' := conjugate_eval hp z u
  rw [← hu,h,zero_mul] at h'
  simp [target] at h'
  have hc : (3:ZMod q) = 0 := by
    linear_combination 4*hp - (2*(p:ZMod q)+1)*h'
  have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hc)
  have := Nat.le_of_dvd (by decide : 0 < 3) hq3
  omega

lemma split_all {p q : ℕ} (hq : q.Prime) (hql : 3 < q) (hp : (p : ZMod q)^2+p+1=0)
    {a : E} (ha : Hit p q a) (hn : a.norm = q) {b : ℕ} {z : E} (hz : z ∣ target p)
    (hd : z.norm = (q:ℤ)^b) : ∃ u : E, u.norm = 1 ∧ z = a^b * u := by
  induction b generalizing z with
  | zero => exact ⟨z,by simpa using hd, by simp⟩
  | succ b ih =>
    have hd' := also_hit hq hql hp hz (hd.symm ▸ dvd_pow_self _ (Nat.succ_ne_zero b))
    obtain ⟨w,hw⟩ := divide hq hp ha hn hd'
    have hw' : w.norm = (q:ℤ)^b := by
      rw [hw,map_mul,hn,pow_succ'] at hd
      exact mul_left_cancel₀ (by exact_mod_cast hq.ne_zero) hd
    have hw'' : w ∣ target p := dvd_trans (by rw [hw]; exact dvd_mul_left w a) hz
    obtain ⟨u,hu,he⟩ := ih hw'' hw'
    exact ⟨u,hu,by rw [hw,he,pow_succ',mul_assoc]⟩

end Hex247838
