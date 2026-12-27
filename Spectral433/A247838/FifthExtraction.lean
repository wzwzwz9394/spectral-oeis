import A247838.FifthUnits
namespace Pent247838
open QuadraticAlgebra

def co (x : E) : E := x^3+(z+1)*x^2+(z^2+z+1)*x+z^3+z^2+z+1

lemma co_identity (x : E) : (x-z)*co x=x^4+x^3+x^2+x+1 := by
  unfold co
  linear_combination -zsum

lemma co_coprime {x y : E} {r : ℕ} (h : (x-z)*co x=y^r)
    (h5 : IsCoprime (5:E) y) : IsCoprime (x-z) (co x) := by
  apply IsRelPrime.isCoprime
  intro d ha hb
  have hco : co x = co z + (x-z)*(x^2+x*z+z^2+(z+1)*(x+z)+(z^2+z+1)) := by
    unfold co
    ring
  have hd : d ∣ co z := by
    rw [hco] at hb
    exact (dvd_add_left (dvd_mul_of_dvd_left ha _)).mp hb
  have hd5 : d ∣ (5:E) := by
    have he : (5:E) = co z*((z-1)*z) := by
      unfold co
      linear_combination -4*zfive+zsum
    rw [he]
    exact dvd_mul_of_dvd_left hd _
  have hdy : d ∣ y^r := h ▸ dvd_mul_of_dvd_left ha _
  exact (show IsCoprime (5:E) (y^r) from h5.pow_right).isRelPrime hd5 hdy

lemma first_root {r : ℕ} (hr : r.Prime) (hl : 7 ≤ r) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 4 ∧ (a*r)%5=1 := by
  have hn : ¬ 5 ∣ r := by
    intro h
    rcases hr.eq_one_or_self_of_dvd _ h with h|h <;> omega
  rcases (by omega : r%5=1 ∨ r%5=2 ∨ r%5=3 ∨ r%5=4) with h|h|h|h
  · exact ⟨1,by decide,by decide,by omega⟩
  · exact ⟨3,by decide,by decide,by omega⟩
  · exact ⟨2,by decide,by decide,by omega⟩
  · exact ⟨4,by decide,by decide,by omega⟩

lemma cunit {a : S} (h : IsUnit (c a)) : IsUnit a := by
  obtain ⟨w,hw⟩ := h.dvd (a:=1)
  exact isUnit_of_dvd_one ⟨w.re,by simpa using congrArg re hw⟩

lemma fifth_eq {R : Type} [CommRing R] [StarRing R] {v w : R} (hw : w^5=1)
    (he : v=w*star v) : star (v^5)=v^5 := by
  rw [star_pow]
  have h := congrArg (fun a : R ↦ a^5) he
  rw [mul_pow,hw,one_mul] at h
  exact h.symm

lemma real_unit {v : E} (hu : IsUnit v) (hs : star v=v) : ∃ u : S, IsUnit u ∧ v=c u := by
  have hi : v.im = 0 := by
    have hh := congrArg im hs
    simp only [im_star] at hh
    have h1 := congrArg re hh
    have h2 := congrArg im hh
    simp only [re_neg,im_neg] at h1 h2
    ext <;> simp <;> omega
  have h' : v = c v.re := by rw [Ecoord v,hi,map_zero,zero_mul,add_zero]; simp
  exact ⟨_,cunit (h' ▸ hu),h'⟩

lemma real_power {R : Type} [CommRing R] [StarRing R]
    (Q : R → Prop) (hh : ∀ {x}, IsUnit x → star x=x → Q x)
    {v w : R} (hu : IsUnit v) (hw : w^5=1) (he : v=w*star v) : Q (v^5) :=
  hh (hu.pow _) (fifth_eq hw he)

lemma real_fifth {v : E} (hu : IsUnit v) : ∃ u : S, IsUnit u ∧ v^5=c u := by
  obtain ⟨w,hw,he⟩ := ratio_five hu
  exact real_power (fun v : E ↦ ∃ u : S, IsUnit u ∧ v=c u) real_unit hu hw he

lemma real_extract {x y : E} {r a : ℕ} (ha : (a*r)%5=1) (h : (x-z)*co x=y^r)
    (h5 : IsCoprime (5:E) y) : ∃ (g : E) (V : S), IsUnit V ∧ g^r=c V*(x-z) := by
  obtain ⟨d,v,hv⟩ := exists_associated_pow_of_mul_eq_pow' (co_coprime h h5) h
  obtain ⟨u,hu,he⟩ := real_fifth v.isUnit
  obtain ⟨j,har⟩ : ∃ j, a*r=5*j+1 := ⟨(a*r)/5,by omega⟩
  refine ⟨d*(v:E)^a,u^j,hu.pow _,?_⟩
  rw [mul_pow,←pow_mul,har,pow_succ,pow_mul,he,←map_pow,←hv]
  ring

lemma im_unit {p r : ℕ} {g : E} {V : S} (hv : IsUnit V) (he : g^r=c V*(p-z)) :
    IsUnit g.im := by
  have hd : c g.im ∣ g-c g.re := ⟨z,by ext <;> simp [z]⟩
  obtain ⟨w,hw⟩ := hd.trans (sub_dvd_pow_sub_pow g (c g.re) r)
  rw [he,←map_pow] at hw
  have h := congrArg im hw
  simp [z,-map_pow] at h
  exact isUnit_of_dvd_unit (show g.im ∣ -V from ⟨w.im,h⟩) hv.neg

lemma zim_unit {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) : IsUnit (z^a).im := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  interval_cases a <;> norm_num [z,t,pow_succ,QuadraticAlgebra.norm_def]

lemma normalize {p r a : ℕ} {g : E} {V : S} (hv : IsUnit V) (he : g^r=c V*(p-z))
    (ha : 1 ≤ a) (ha' : a ≤ 4) :
    ∃ u W : S, IsUnit W ∧ (c u + z^a)^r = c W*(p-z) := by
  obtain ⟨b,hb⟩ := (im_unit hv he).dvd (a:=(z^a).im)
  have hb' := isUnit_of_dvd_unit (show b ∣ (z^a).im from ⟨g.im,by rw [hb,mul_comm]⟩)
    (zim_unit ha ha')
  have hw : c (b*g.re-(z^a).re)+z^a=c b*g := by
    ext <;> simp [hb,mul_comm]
  refine ⟨b*g.re-(z^a).re,b^r*V,(hb'.pow _).mul hv,?_⟩
  rw [hw,mul_pow,he,map_mul,map_pow,mul_assoc]

end Pent247838
#print axioms Pent247838.normalize
