import A247838.Hexagon
import A247838.Tiny

namespace Hex247838
open QuadraticAlgebra

lemma six_unit {u : E} (h : u.norm = 1) : u^6 = 1 := by
  obtain ⟨x,y⟩ := u
  simp [norm_def] at h
  have hx : x^2 ≤ 1 := by nlinarith only [h,sq_nonneg (x+2*y)]
  have hy : y^2 ≤ 1 := by nlinarith only [h,sq_nonneg (2*x+y)]
  have x1 : -1 ≤ x := by nlinarith
  have x2 : x ≤ 1 := by nlinarith
  have y1 : -1 ≤ y := by nlinarith
  have y2 : y ≤ 1 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at h
  all_goals ext <;> norm_num [pow_succ]

lemma six_rem {u : E} (hu : u^6 = 1) (r : ℕ) : u^r = u^(r%6) := by
  calc
    _ = u^(r%6 + 6*(r/6)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, hu, one_pow, mul_one]

lemma r_mod {r : ℕ} (hr : r.Prime) (hl : 5 ≤ r) : r%6 = 1 ∨ r%6 = 5 := by
  have hh : ¬ 3 ∣ r := fun hd ↦ by rcases hr.eq_one_or_self_of_dvd 3 hd with h|h <;> omega
  have := hr.eq_two_or_odd
  omega

lemma extract {p q k r : ℕ} (hq : q.Prime) (hql : 3 < q) (hk : 0 < k)
    (hr : r.Prime) (hl : 5 ≤ r) (he : (target p).norm = ((q:ℤ)^k)^r) :
    ∃ z : E, z^r = target p ∧ z.norm = (q:ℤ)^k := by
  rw [← pow_mul] at he
  have hp : (p:ZMod q)^2+p+1=0 := by
    have hh : ((target p).norm:ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (he.symm ▸ dvd_pow_self _ (by positivity : k*r ≠ 0))
    simpa [target,norm_def,sq] using hh
  obtain ⟨a,ha,hn⟩ := small_vector hq (hq.eq_two_or_odd'.resolve_left (by omega)) hp
  obtain ⟨u,hu,he'⟩ := split_all hq hql hp ha hn (dvd_refl (target p)) he
  have h6 := six_unit hu
  have hd : (r*r)%6=1 := by
    rw [Nat.mul_mod]
    rcases r_mod hr hl with h|h <;> rw [h]
  refine ⟨a^k * u^r, ?_, ?_⟩
  · rw [mul_pow,← pow_mul,← pow_mul,six_rem h6,hd,pow_one,←he']
  · rw [map_mul,map_pow,map_pow,hu,hn,one_pow,mul_one]

lemma im_one {p r : ℕ} {z : E} (he : z^r = target p) : z.im = 1 ∨ z.im = -1 := by
  have hd : (z.im : E) ∣ z - (z.re:E) := ⟨omegaE, by ext <;> simp [omegaE]⟩
  obtain ⟨v,hv⟩ := hd.trans (sub_dvd_pow_sub_pow z (z.re:E) r)
  rw [he,← Int.cast_pow] at hv
  have h := congrArg im hv
  simp [target] at h
  rw [←Int.cast_pow,im_intCast,sub_zero] at h
  have hd : z.im.natAbs ∣ 1 := by simpa using Int.natAbs_dvd_natAbs.mpr (show z.im ∣ (1:ℤ) from ⟨v.im,h⟩)
  have := Nat.eq_one_of_dvd_one hd
  omega

lemma re_dvd {p r : ℕ} {z : E} (he : z^r = target p) {w : E} {d : ℤ}
    (hd : (d:E) ∣ z-w) (hw : (w^r).re=0) : d ∣ (p:ℤ) := by
  obtain ⟨v,hv⟩ := hd.trans (sub_dvd_pow_sub_pow z w r)
  rw [he] at hv
  have h := congrArg re hv
  simp [target,hw] at h
  exact ⟨v.re,h⟩

lemma small_factor {p r : ℕ} (hr : r.Prime) (hl : 5 ≤ r)
    {z : E} (he : z^r = target p) :
    z.re ∣ (p:ℤ) ∨ (z.re+z.im) ∣ (p:ℤ) := by
  rcases r_mod hr hl with h|h
  · left
    apply re_dvd he (w:=(z.im:E)*omegaE)
    · exact ⟨1,by ext <;> simp [omegaE]⟩
    · have h6 : omegaE^6=1 := six_unit (by simp [omegaE,norm_def])
      rw [mul_pow,six_rem h6,h,pow_one,←Int.cast_pow]
      simp [omegaE]
      rw [←Int.cast_pow,im_intCast]
  · right
    apply re_dvd he (w:=(z.im:E)*(omegaE-1))
    · exact ⟨1,by ext <;> simp [omegaE]⟩
    · have h6 : (omegaE-1)^6=1 := six_unit (by simp [omegaE,norm_def])
      have h5 : (omegaE-1)^5 = -omegaE := by ext <;> norm_num [omegaE,pow_succ]
      rw [mul_pow,six_rem h6,h,h5,←Int.cast_pow]
      simp [omegaE]
      rw [←Int.cast_pow,im_intCast]

lemma clash {p : ℕ} (hp : p.Prime) {x y : ℤ} (hy : y=1 ∨ y= -1)
    (hd : x ∣ (p:ℤ)) (hlo : 3 < x^2+x*y+1) (hhi : x^2+x*y+1 < p) : False := by
  have hd' : x.natAbs ∣ p := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  rcases hp.eq_one_or_self_of_dvd _ hd' with h|h
  · have : x=1 ∨ x= -1 := by omega
    rcases this with h|h <;> rcases hy with h'|h' <;> norm_num [h,h'] at hlo
  have hx : x = (p:ℤ) ∨ x = -(p:ℤ) := by omega
  rcases hx with h|h <;> rcases hy with h'|h' <;> rw [h,h'] at hhi <;> nlinarith [sq_nonneg ((p:ℤ)-1)]

end Hex247838

namespace OMA.S_oeis_a247838
open Hex247838 QuadraticAlgebra
theorem no_three_prime_power {p q k r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : 3 ∣ q-1) (hk : 0 < k) (hr : r.Prime) (hl : 3 < r) :
    repunit p 3 ≠ (q^k)^r := by
  intro he
  have hq4 : 3 < q := by have := hq.two_le; omega
  have hr5 : 5 ≤ r := by have := hr.eq_two_or_odd; omega
  have hn : (target p).norm = ((q:ℤ)^k)^r := by
    have h := congrArg (Nat.cast : ℕ → ℤ) he
    norm_num [repunit,Finset.sum_range_succ] at h
    simp [target,norm_def]
    linarith only [h]
  obtain ⟨z,hz,hzn⟩ := extract hq hq4 hk hr hr5 hn
  have hl' : (3:ℤ) < z.norm := by
    rw [hzn]
    exact_mod_cast hq4.trans_le (Nat.le_self_pow hk.ne' q)
  have hu' : z.norm < (p:ℤ) := by
    rw [hzn]
    suffices q^k < p by exact_mod_cast this
    by_contra! h
    exact not_le_of_gt (value_small hp.one_lt he).1
      ((Nat.pow_le_pow_right hp.pos hl.le).trans (Nat.pow_le_pow_left h _))
  have hb := im_one hz
  have hsq : z.im^2=1 := by rcases hb with h|h <;> norm_num [h]
  simp [norm_def] at hl' hu'
  rcases small_factor hr hr5 hz with h|h
  · exact clash hp hb h (by linarith only [hsq,hl']) (by linarith only [hsq,hu'])
  · have hb' : -z.im=1 ∨ -z.im= -1 := by omega
    exact clash hp hb' h (by linarith only [hsq,hl']) (by linarith only [hsq,hu'])

end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.no_three_prime_power
