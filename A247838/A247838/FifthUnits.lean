import A247838.Pentagon

namespace Pent247838
open QuadraticAlgebra

/-- A bound for each coordinate of a cyclotomic integer of relative norm one. -/
lemma spread {a b c d e : ℤ}
    (h : (a-b)^2 + (a-c)^2 + (a-d)^2 + (a-e)^2 + (b-c)^2 + (b-d)^2 +
      (b-e)^2 + (c-d)^2 + (c-e)^2 + (d-e)^2 = 4) : -1 ≤ a-b ∧ a-b ≤ 1 := by
  have ha : 5*(a-b)^2 ≤ 8 := by
    linarith only [h,sq_nonneg (a+b-2*c),sq_nonneg (a+b-2*d),sq_nonneg (a+b-2*e),
      sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (d-e)]
  constructor <;> nlinarith

lemma torsion {w : E} (hw : w.norm = 1) : w^5=1 ∨ w^5= -1 := by
  obtain ⟨⟨a,b⟩,⟨x,y⟩⟩ := w
  have h := hw
  rw [QuadraticAlgebra.norm_def] at h
  replace h := congrArg (fun u : S ↦ 4*u.re-2*u.im) h
  simp [t] at h
  have h1 := spread (a:=a-b+y) (b:=y-b) (c:=x) (d:= -b) (e:=0) (by linarith only [h])
  have h2 := spread (a:=0) (b:= -b) (c:=x) (d:=a-b+y) (e:=y-b) (by linarith only [h])
  have h3 := spread (a:=x) (b:=0) (c:=a-b+y) (d:= -b) (e:=y-b) (by linarith only [h])
  have h4 := spread (a:=y-b) (b:= -b) (c:=x) (d:=0) (e:=a-b+y) (by linarith only [h])
  let f : Fin 3 → ℤ := fun i ↦ i.val-1
  have hs (j : ℤ) (hl : -1 ≤ j) (hu : j ≤ 1) : ∃ i, j = f i :=
    ⟨⟨(j+1).toNat,by omega⟩,by unfold f; dsimp; omega⟩
  obtain ⟨i,rfl⟩ := hs a (by omega) (by omega)
  obtain ⟨j,rfl⟩ := hs b (by omega) (by omega)
  obtain ⟨k,rfl⟩ := hs x (by omega) (by omega)
  obtain ⟨l,rfl⟩ := hs y (by omega) (by omega)
  have hc : ∀ i j k l : Fin 3, let u : E := ⟨⟨f i,f j⟩,⟨f k,f l⟩⟩
      u.norm=1 → u^5=1 ∨ u^5= -1 := by
    unfold f
    decide +kernel
  exact hc i j k l hw

lemma no_anti {v : E} (hu : IsUnit v) (hs : star v = -v) : False := by
  have h := congrArg re hs
  simp at h
  have he : 4*v.norm = (3+t)*v.im^2 := by
    rw [norm_def]
    linear_combination (2*v.re + t*v.im)*h - v.im^2*tsq
  have hi : ((4:S).norm:ℤ) = 16 := by norm_num [norm_def]
  have hj : ((3+t:S).norm:ℤ) = 5 := by norm_num [norm_def,t]
  have he' := congrArg (fun x : S ↦ x.norm) he
  rw [map_mul,map_mul,hi,hj] at he'
  have hv : IsUnit (v.norm.norm) := (hu.map QuadraticAlgebra.norm).map QuadraticAlgebra.norm
  rcases Int.isUnit_iff.mp hv with h|h <;> omega

lemma starUnit {u : E} (hu : IsUnit u) : IsUnit (star u) := by
  obtain ⟨a,ha⟩ := hu.dvd (a:=1)
  exact isUnit_of_dvd_one ⟨star a, by rw [←star_mul',←ha,star_one]⟩

lemma ratio_unit {u : E} (hu : IsUnit u) : ∃ w : E, w.norm=1 ∧ u=w*star u := by
  have hs := starUnit hu
  obtain ⟨w,hw⟩ := hs.dvd (a:=u)
  rw [mul_comm] at hw
  have h1 : w*star w=1 := by
    have h := congrArg star hw
    rw [star_mul,star_star] at h
    have h' : (w*star w)*u=1*u := by linear_combination -hw - w*h
    exact mul_right_cancel₀ hu.ne_zero h'
  have he : w.norm=1 := by
    have h := QuadraticAlgebra.algebraMap_norm_eq_mul_star w
    rw [h1] at h
    change c w.norm = 1 at h
    simpa using congrArg re h
  exact ⟨w,he,hw⟩


lemma fifth_sign {R : Type} [CommRing R] [StarRing R]
    (hn : ∀ {v : R}, IsUnit v → star v = -v → False)
    {x w : R} (hu : IsUnit x) (h : x = w*star x) (hw : w^5= -1) : False := by
  apply hn (hu.pow 5)
  rw [star_pow]
  calc
    _ = -(w*star x)^5 := by rw [mul_pow,hw,neg_one_mul,neg_neg]
    _ = _ := congrArg (fun a : R ↦ -a^5) h.symm

lemma ratio_five {u : E} (hu : IsUnit u) : ∃ w : E, w^5=1 ∧ u=w*star u := by
  obtain ⟨w,he,hw⟩ := ratio_unit hu
  refine ⟨w,?_,hw⟩
  rcases torsion he with h|h
  · exact h
  exact (fifth_sign no_anti hu hw h).elim

end Pent247838
