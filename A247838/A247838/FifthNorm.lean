import A247838.Pentagon
namespace Pent247838
open QuadraticAlgebra
noncomputable section

def ev (u : ℝ) (h : u^2=1-u) : S →+* ℝ where
  toFun x := (x.re:ℝ)+u*x.im
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp
    linear_combination -(x.im:ℝ)*y.im*h

def Pair (f g : S →+* ℝ) : Prop := ∀ x, f x * g x = (x.norm : ℝ)

lemma two_places : ∃ f g : S →+* ℝ, Pair f g := by
  let a : ℝ := (Real.sqrt 5-1)/2
  have ha : a^2=1-a := by unfold a; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hb : (-1-a)^2=1-(-1-a) := by linarith
  refine ⟨ev a ha,ev _ hb,?_⟩
  intro x
  simp [ev,QuadraticAlgebra.norm_def]
  linear_combination -(x.im:ℝ)^2*ha

def tr (a : ℕ) : S := 2*(z^a).re+t*(z^a).im
lemma zNorm : z.norm=1 := by simp [z,QuadraticAlgebra.norm_def]
lemma trval {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) :
    tr a=t ∨ tr a= -1-t := by
  interval_cases a
  · left; ext <;> norm_num [tr,z,t,pow_succ]
  · right; ext <;> norm_num [tr,z,t,pow_succ]
  · right; ext <;> norm_num [tr,z,t,pow_succ]
  · left; ext <;> norm_num [tr,z,t,pow_succ]

lemma trSq {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) :
    (tr a)^2=1-tr a ∧ (4-(tr a)^2).norm=5 := by
  rcases trval ha ha' with h|h <;> rw [h] <;> constructor
  all_goals try ext
  all_goals norm_num [t,sq,QuadraticAlgebra.norm_def]

lemma boundTrace {x : ℝ} (h : x^2=1-x) : x^2 < 4 := by
  nlinarith [sq_nonneg (x+1)]

lemma bound_square (x y : ℝ) : (4-x^2)*y^2 ≤ 4*(y^2+x*y+1) := by
  nlinarith only [sq_nonneg (x*y+2)]

lemma qnorm_expr (a : ℕ) (u : S) : (c u + z^a).norm=u^2 + tr a*u + 1 := by
  have h : (z^a).norm=1 := by rw [map_pow,zNorm,one_pow]
  rw [QuadraticAlgebra.norm_def] at h ⊢
  simp only [re_add,im_add,cre,cim,zero_add,tr]
  linear_combination h

lemma size_norm {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) (u : S) :
    5*u.norm^2 ≤ 16*(c u+z^a).norm.norm := by
  obtain ⟨f,g,h⟩ := two_places
  obtain ⟨ht,h5⟩ := trSq ha ha'
  have hA (F : S →+* ℝ) : 0 ≤ 4-(F (tr a))^2 := by
    apply sub_nonneg.mpr
    apply (boundTrace _).le
    simpa using congrArg F ht
  have he : (4-(f (tr a))^2)*(4-(g (tr a))^2) = 5 := by
    have h' := h (4-(tr a)^2)
    rw [h5,map_sub,map_sub,map_pow,map_pow,show (4:S)=1+1+1+1 by norm_num] at h'
    simp only [map_add,map_one] at h'
    norm_num at h'
    exact h'
  have h1 := bound_square (f (tr a)) (f u)
  have h2 := bound_square (g (tr a)) (g u)
  have hm := mul_le_mul h1 h2 (mul_nonneg (hA g) (sq_nonneg _))
    ((mul_nonneg (hA f) (sq_nonneg _)).trans h1)
  have hh : 5*(u.norm:ℝ)^2 ≤ 16*((c u+z^a).norm.norm:ℝ) := by
    rw [← h,← h,qnorm_expr]
    simp only [map_add,map_mul,map_one,map_pow]
    rw [←he]
    linarith only [hm]
  exact_mod_cast hh

lemma abs_norm_eq {p y r : ℕ} {v : E} {V : S} (hr : 0 < r) (hV : IsUnit V)
    (he : v^r = c V*(p-z)) (hn : p^4+p^3+p^2+p+1=y^r) : v.norm.norm.natAbs = y := by
  have h : ((p:E)-z).norm.norm = (y:ℤ)^r := by
    have h' : (p:ℤ)^4+p^3+p^2+p+1=(y:ℤ)^r := by exact_mod_cast hn
    rw [← h']
    rw [QuadraticAlgebra.norm_def,QuadraticAlgebra.norm_def]
    simp only [re_sub,im_sub,re_natCast,im_natCast]
    simp [z,t]
    ring
  have hc : (c V).norm=V^2 := QuadraticAlgebra.norm_algebraMap V
  have hV' : V.norm^2=1 := by
    rcases Int.isUnit_iff.mp (hV.map QuadraticAlgebra.norm) with hh|hh <;> norm_num [hh]
  have he' := congrArg (fun x : E ↦ x.norm.norm) he
  simp only [map_pow,map_mul,h,hc,hV',one_mul] at he'
  have hab := congrArg Int.natAbs he'
  apply Nat.pow_left_injective hr.ne'
  simpa [Int.natAbs_pow] using hab

lemma abs_norm_five {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) :
    (c (-1)+z^a).norm.norm=5 := by
  rw [qnorm_expr]
  rcases trval ha ha' with h|h <;> norm_num [h,t,QuadraticAlgebra.norm_def]

lemma unit_u {p r a y : ℕ} {u V : S} (hp : p.Prime) (hp8 : 8 ≤ p)
    (ha : 1 ≤ a) (ha' : a ≤ 4) (har : (a*r)%5 = 1)
    (hV : IsUnit V) (he : (c u+z^a)^r=c V*(p-z))
    (hy : (c u+z^a).norm.norm.natAbs=y) (hyp : y < p) : u.norm=1 ∨ u.norm= -1 := by
  have hd : u ∣ (p:S) := by
    have h0 : c u ∣ (c u+z^a)-z^a := by simp
    obtain ⟨w,hw⟩ := h0.trans (sub_dvd_pow_sub_pow _ _ r)
    have hz : (z^a)^r=z := by rw [←pow_mul,zrem,har,pow_one]
    rw [he,hz] at hw
    have h := congrArg re hw
    simp [z] at h
    obtain ⟨v,hv⟩ := hV.dvd (a:=1)
    refine ⟨w.re*v,?_⟩
    linear_combination v*h + p*hv
  have hdiv := map_dvd (QuadraticAlgebra.norm : S →* ℤ) hd
  rw [QuadraticAlgebra.norm_natCast] at hdiv
  have hdiv' : u.norm.natAbs ∣ p^2 := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdiv
  have hb : u.norm.natAbs < p := by
    have h := size_norm ha ha' u
    by_contra! hh
    have hx : (p:ℤ)^2 ≤ u.norm^2 := by
      have hj : (p:ℤ) ≤ |u.norm| := by
        simpa using (show (p:ℤ) ≤ (u.norm.natAbs:ℤ) by exact_mod_cast hh)
      nlinarith only [sq_abs u.norm,pow_le_pow_left₀ (by positivity) hj 2]
    have h' : (c u+z^a).norm.norm < (p:ℤ) := by omega
    nlinarith
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hdiv'
  have hi0 : i=0 := by
    by_contra h
    have := Nat.le_self_pow h p
    omega
  rw [hi0,pow_zero] at hi
  omega

end
end Pent247838
