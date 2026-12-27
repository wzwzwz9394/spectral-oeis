import Mathlib

/-!
Integral coordinates for a fifth root of unity, and transfer of the
Mathlib class number one theorem for this particular cyclotomic field.
-/
namespace Pent247838
open QuadraticAlgebra NumberField IsCyclotomicExtension
abbrev S := QuadraticAlgebra ℤ 1 (-1)
def t : S := ⟨0,1⟩
abbrev E := QuadraticAlgebra S (-1) t
def z : E := ⟨0,1⟩
abbrev c : S →+* E := algebraMap S E

@[simp] lemma cre (x : S) : (c x).re=x := rfl
@[simp] lemma cim (x : S) : (c x).im=0 := rfl
lemma tsq : t*t = 1-t := by ext <;> norm_num [t]
lemma zfive : z^5 = 1 := by ext <;> norm_num [z,t,pow_succ]
lemma zsum : z^4 + z^3 + z^2 + z + 1 = 0 := by ext <;> norm_num [z,t,pow_succ]
lemma zsum' : z^4 + z = c t := by ext <;> norm_num [z,t,pow_succ]
lemma zrem (i : ℕ) : z^i = z^(i%5) := by
  calc
    _ = z^(i%5 + 5*(i/5)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, zfive, one_pow, mul_one]

lemma Scoord (x : S) : x = (x.re : S) + (x.im:S)*t := by ext <;> simp [t]
lemma Ecoord (x : E) : x = c x.re + c x.im*z := by ext <;> simp [z]

lemma surj {A : Type} [CommRing A] (f : A →ₐ[ℤ] E) (w : A) (hw : f w = z) :
    Function.Surjective f := by
  have h (x : S) : ∃ a, f a = c x := by
    refine ⟨x.re+x.im*(w^4+w), ?_⟩
    rw [map_add,map_mul,map_add,map_pow,hw,zsum',map_intCast,map_intCast]
    simpa using (congrArg c (Scoord x)).symm
  intro x
  obtain ⟨a,ha⟩ := h x.re
  obtain ⟨b,hb⟩ := h x.im
  exact ⟨a+b*w,by rw [map_add,map_mul,ha,hb,hw,← Ecoord]⟩

open Polynomial in
lemma field_coordinates (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K] : Nonempty ((𝓞 K) ≃+* E) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : IsCyclotomicExtension {5^1} ℚ K := by simpa using
    (inferInstance : IsCyclotomicExtension {5} ℚ K)
  have hζ := zeta_spec (5^1) ℚ K
  let b := hζ.integralPowerBasisOfPrimePow
  let i : (𝓞 K) →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  have hi : Function.Injective i := RingOfIntegers.coe_injective
  have hgen : i b.gen = zeta (5^1) ℚ K := by
    unfold b
    rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen]
    rfl
  have hzero : aeval z (minpoly ℤ b.gen) = 0 := by
    rw [← minpoly.algHom_eq i hi,hgen,← cyclotomic_eq_minpoly hζ (by decide),pow_one,
      cyclotomic_prime]
    simp [Finset.sum_range_succ]
    linear_combination zsum
  let f := b.lift z hzero
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    by_contra h
    obtain ⟨m,hm,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero h)
    have h' := map_dvd f hd
    rw [hx, zero_dvd_iff,f.commutes] at h'
    have he : (m:E) = 0 := by simpa using h'
    have ha := congrArg (fun u : E ↦ u.re.re) he
    exact hm (by simpa using ha)
  exact ⟨RingEquiv.ofBijective f ⟨hf,surj f b.gen (PowerBasis.lift_gen ..)⟩⟩

abbrev K := CyclotomicField.{0} 5 ℚ
local instance cyclotomicFive : IsCyclotomicExtension {5} ℚ K := by
  convert CyclotomicField.isCyclotomicExtension 5 ℚ using 1
  all_goals rfl
instance eDomain : IsDomain E := by
  obtain ⟨f⟩ := field_coordinates K
  exact Function.Injective.isDomain f.symm f.symm.injective

instance ePrincipal : IsPrincipalIdealRing E := by
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.five_pid K
  obtain ⟨f⟩ := field_coordinates K
  exact IsPrincipalIdealRing.of_surjective f f.surjective

end Pent247838
#print axioms Pent247838.ePrincipal
#print axioms Pent247838.eDomain
