import A247838.Finite

/-!
Length five and exponent three for a prime base. The cubic multiplier detects
both nontrivial cube roots of unity modulo p at once. The search in small
bases supplies only brackets, which are verified in the kernel.
-/
namespace OMA.S_oeis_a247838
open Finset

def cubeFloor (q : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k+1, lo =>
      let z := lo + 2^k
      cubeFloor q k (if z^3 < q then z else lo)

def cubeGap (p : ℕ) : Bool :=
  let q := rf p 5
  let r := cubeFloor q 14 1
  decide (r^3 < q ∧ q < (r+1)^3)

set_option maxRecDepth 2048 in
theorem certifiedCubes : ∀ i : Fin 510, cubeGap (i.val+2) = true := by decide +kernel

lemma cube_size {p q : ℕ} (hp : 512 ≤ p) (he : repunit p 5 = q^3) :
    4*p ≤ q ∧ 30*q ≤ p^2 := by
  have hq : q^3 = 1+p+p^2+p^3+p^4 := by rw [← he]; simp [repunit,sum_range_succ]
  obtain ⟨r,hr⟩ : ∃ r, p = r + 512 := ⟨p-512, by omega⟩
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
    calc
      _ = 64 * p^3 := by ring
      _ ≤ p * p^3 := Nat.mul_le_mul_right _ (by omega)
      _ = p^4 := by ring
      _ ≤ _ := by omega
  · have h2 : q^3 ≤ 2*p^4 := by
      have h := repunit_identity (n := 5) (show 1 < p by omega)
      rw [he] at h
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
      calc
        _ ≤ p^5 := by omega
        _ = p^4 * p := by ring
        _ ≤ p^4 * (2*(p-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow]
    calc
      _ ≤ 30^3 * (2*p^4) := Nat.mul_le_mul_left _ h2
      _ = 54000*p^4 := by ring
      _ ≤ p^2 * p^4 := Nat.mul_le_mul_right _
        ((show (54000:ℕ) ≤ 512^2 by decide).trans (Nat.pow_le_pow_left hp _))
      _ = _ := by ring

lemma cube_nontrivial {p q : ℕ} (hp : 512 ≤ p) (he : repunit p 5 = q^3) :
    (q : ZMod p) ≠ 1 := by
  obtain ⟨hl,hu⟩ := cube_size hp he
  intro hone
  have hd : p ∣ q-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega),Nat.cast_one,hone,sub_self]
  obtain ⟨k,hk⟩ := hd
  have hq : q = p*k+1 := by omega
  have h3k : 3*k < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    nlinarith [hu]
  have hq3 : q^3 = 1+p+p^2+p^3+p^4 := by rw [← he]; simp [repunit,sum_range_succ]
  have hid : 3*k + 3*k^2*p + k^3*p^2 = 1+p+p^2+p^3 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
    rw [hq] at hq3
    linarith
  have hc := congrArg (fun t : ℕ ↦ (t : ZMod p)) hid
  push_cast at hc
  simp only [ZMod.natCast_self, zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,add_zero] at hc
  have hmod : 3*k ≡ 1 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hc)
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt h3k,Nat.mod_eq_of_lt (show 1 < p by omega)] at hmod
  omega

def a5 (x : ℤ) := 405*x-486
def b5 (x : ℤ) := 6*x^3+27*x^2+243*x-486
def c5 (x : ℤ) := 20*x^4+15*x^3-81*x+486
def witness5 (x z : ℤ) := a5 x*z^2 + b5 x*z - c5 x

lemma witness_size {x z : ℤ} (hx : 512 ≤ x) (hz : 4*x ≤ z) (hu : 30*z ≤ x^2) :
    0 < witness5 x z ∧ witness5 x z < x^5 := by
  obtain ⟨r,hr,he⟩ : ∃ r : ℤ, 0 ≤ r ∧ x = r+512 := ⟨x-512,by omega,by omega⟩
  have hx0 : 0 < x := by omega
  have hz0 : 0 < z := by omega
  have ha : 0 < a5 x := by unfold a5; omega
  have hb0 : 6*x^3 ≤ b5 x := by
    unfold b5; nlinarith only [hx,sq_nonneg x]
  have hb : b5 x ≤ 7*x^3 := by
    apply sub_nonneg.mp
    rw [he]; unfold b5; ring_nf; positivity
  have hc0 : 0 < c5 x := by
    rw [he]; unfold c5; ring_nf; positivity
  have hc : c5 x < 24*x^4 := by
    apply sub_pos.mp
    rw [he]; unfold c5; ring_nf; positivity
  unfold witness5
  constructor
  · have h : 24*x^4 ≤ b5 x * z := calc
      _ = (6*x^3) * (4*x) := by ring
      _ ≤ _ := mul_le_mul hb0 hz (by positivity) ((show 0 ≤ 6*x^3 by positivity).trans hb0)
    linarith only [h,hc,mul_pos ha (sq_pos_of_pos hz0)]
  · have h1 : 900*(a5 x*z^2) ≤ 405*x^5 := calc
      _ = a5 x*(30*z)^2 := by ring
      _ ≤ 405*x*(x^2)^2 := by
        have h' : a5 x ≤ 405*x := by unfold a5; omega
        gcongr
      _ = _ := by ring
    have h2 : 30*(b5 x*z) ≤ 7*x^5 := calc
      _ = b5 x*(30*z) := by ring
      _ ≤ 7*x^3*x^2 := by gcongr
      _ = _ := by ring
    linarith only [h1,h2,hc0,pow_pos hx0 5]

lemma witness_identity {x z : ℤ} (h : z^3 = 1+x+x^2+x^3+x^4) :
    x^5 ∣ (a5 x*z-b5 x) * witness5 x z := by
  refine ⟨-224370+164655*x+120*x^2-(8424+36*x)*z, ?_⟩
  unfold witness5 a5 b5 c5
  linear_combination (405*x-486)^2 * h

theorem no_cube_five {p q : ℕ} (hp : p.Prime) : repunit p 5 ≠ q^3 := by
  intro he
  by_cases h512 : p < 512
  · have h := certifiedCubes ⟨p-2,by omega⟩
    change cubeGap (p-2+2) = true at h
    rw [Nat.sub_add_cancel hp.two_le] at h
    unfold cubeGap at h
    simp only [rf_eq hp.one_lt,he,decide_eq_true_eq] at h
    obtain ⟨h1,h2⟩ := h
    generalize cubeFloor (q^3) 14 1 = r at h1 h2
    rcases le_or_gt q r with h'|h'
    · exact (not_le_of_gt h1) (Nat.pow_le_pow_left h' _)
    · exact (not_le_of_gt h2) (Nat.pow_le_pow_left h' _)
  have hp5 : 512 ≤ p := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hc : IsCoprime (p : ℤ) (a5 p*q-b5 p) := by
    rw [(Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h486 : (486 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 486 p).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide : 0 < 486) hd
      omega
    have hq := cube_nontrivial hp5 he
    unfold a5 b5
    push_cast
    simp only [ZMod.natCast_self, zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,add_zero]
    intro h
    apply mul_ne_zero h486 (sub_ne_zero.mpr hq)
    linear_combination -h
  have hq3 : q^3 = 1+p+p^2+p^3+p^4 := by rw [← he]; simp [repunit,sum_range_succ]
  have hi : (p:ℤ)^5 ∣ witness5 p q :=
    hc.pow_left.dvd_of_dvd_mul_left (witness_identity (by exact_mod_cast hq3))
  obtain ⟨hl,hu⟩ := cube_size hp5 he
  obtain ⟨hpos,hlt⟩ := witness_size (x := p) (z := q)
    (by exact_mod_cast hp5) (by exact_mod_cast hl) (by exact_mod_cast hu)
  exact (not_le_of_gt hlt) (Int.le_of_dvd hpos hi)
end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.no_cube_five
