import A247838.Pentagon
namespace Pent247838
open QuadraticAlgebra

lemma reduced {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) {v : S} (h : (r:S) ∣ v^2) :
    (r:S) ∣ v := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨u,hu⟩ := h
  have h1 := congrArg (fun x : S ↦ (x.re : ZMod r)) hu
  have h2 := congrArg (fun x : S ↦ (x.im : ZMod r)) hu
  simp [sq] at h1 h2
  have hb : (v.im:ZMod r)=0 := by
    have h5 : (5:ZMod r)≠0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 5 r).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide : 0<5) hd
      omega
    have he : (5:ZMod r)*v.im^3=0 := by
      linear_combination 4*(v.im:ZMod r)*h1 - (2*(v.re:ZMod r)+v.im)*h2
    exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp he |>.resolve_left h5)
  have ha : (v.re:ZMod r)=0 := by
    rw [hb] at h1
    simpa using h1
  obtain ⟨a,ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  obtain ⟨b,hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  exact ⟨⟨a,b⟩,by ext <;> simp [ha',hb']⟩

lemma strip {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) {v : S} {n : ℕ}
    (h : (r:S) ∣ v^(n+1)) : (r:S) ∣ v := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    apply reduced hr hr7
    rw [←pow_mul]
    exact h.trans (pow_dvd_pow _ (by omega))

lemma congruence {p r a : ℕ} (hp : 1 < p) (hr : r.Prime) (hr7 : 7 ≤ r)
    (har : (a*r)%5=1) (hd : r ∣ p-1) {u V : S} (he : (c u + z^a)^r = c V*(p-z)) :
    (r:S) ∣ u+1 := by
  have hz : (z^a)^r=z := by
    rw [← pow_mul,zrem,har,pow_one]
  have hv : (r:E) ∣ c V*(p-z)-(c (u^r)+z) := by
    rw [← he,add_pow_prime_eq hr,hz,← map_pow,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  obtain ⟨w,hw⟩ := hv
  have h1 := congrArg re hw
  have h2 := congrArg im hw
  simp [z,-map_pow] at h1 h2
  obtain ⟨j,hj⟩ := hd
  have hp' : (p:S)-1=r*(j:S) := by
    have h := congrArg (fun x : ℕ ↦ (x:S)) hj
    simpa [Nat.cast_sub hp.le] using h
  have hdv : (r:S) ∣ u^r+1 := by
    refine ⟨V*j - w.re-w.im,?_⟩
    linear_combination V*hp' - h1 - h2
  apply strip hr hr7 (n:=r-1)
  rw [Nat.sub_add_cancel hr.pos,add_pow_prime_eq hr,one_pow]
  exact dvd_add hdv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)

end Pent247838
