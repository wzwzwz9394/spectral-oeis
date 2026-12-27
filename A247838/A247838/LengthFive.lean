import A247838.LengthThree
import A247838.FifthExtraction
import A247838.FifthEnd
namespace Pent247838
open QuadraticAlgebra
noncomputable section

def realF (f : S →+* ℝ) : E →+ ℝ where
  toFun x := f x.re
  map_zero' := by simp
  map_add' := by simp

def imagF (f : S →+* ℝ) : E →+ ℝ where
  toFun x := f x.im
  map_zero' := by simp
  map_add' := by simp

lemma impossible {p r a : ℕ} (hp : 8 ≤ p) (ha : (a*r)%5=1) {u V : S}
    (he : (c u+z^a)^r=c V*(p-z)) {f : S →+* ℝ} (hf : r*|f u| < 1/6) : False := by
  have aux (F : E →+ ℝ) (hl : (F 1 = 1 ∧ F z = 0) ∨ (F 1 = 0 ∧ F z = 1))
      (hc : ∀ x w, F (c x*w)=f x*F w) : |F (c V*(p-z)) - F z| < 2/5 := by
    have h := (variation f F hc (fixed_bound f F hl hc) u a r 0).trans_lt
      (binom_small (abs_nonneg _) hf)
    have hz : z^(a*r)=z := by rw [zrem,ha,pow_one]
    rwa [add_zero,pow_zero,mul_one,hz,he] at h
  have h1 := aux (realF f) (by simp [realF,z]) (by intros; simp [realF])
  have h2 := aux (imagF f) (by simp [imagF,z]) (by intros; simp [imagF])
  simp [realF,z] at h1
  simp [imagF,z] at h2
  have hl : (8:ℝ) ≤ p := by exact_mod_cast hp
  rw [abs_lt] at h2
  nlinarith [neg_le_abs (f V)]

theorem no_five {p y r : ℕ} (hp : p.Prime) (hy5 : 5 < y) (hyp : y < p)
    (hco : Nat.Coprime 5 y) (hr : r.Prime) (hr7 : 7 ≤ r) (hd : r ∣ p-1)
    (hn : p^4+p^3+p^2+p+1=y^r) : False := by
  have hp8 : 8 ≤ p := by
    have := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hd
    omega
  obtain ⟨a,ha,ha',har⟩ := first_root hr hr7
  have h : ((p:E)-z)*co p=(y:E)^r := by rw [co_identity]; exact_mod_cast hn
  have h5 : IsCoprime (5:E) (y:E) := by simpa using (hco.cast (R:=E))
  obtain ⟨g,v,hv,he⟩ := real_extract har h h5
  obtain ⟨u,V,hV,he'⟩ := normalize hv he ha ha'
  have hy := abs_norm_eq hr.pos hV he' hn
  have hunit := unit_u hp hp8 ha ha' har hV he' hy hyp
  have hdv := congruence hp.one_lt hr hr7 har hd he'
  have hne : u ≠ -1 := by
    intro h'
    rw [h',abs_norm_five ha ha'] at hy
    omega
  obtain ⟨f,hf⟩ := small_place hr7 hunit hdv hne
  exact impossible hp8 har he' hf

end
end Pent247838

namespace OMA.S_oeis_a247838
open Finset ArithmeticFunction OAI.NumberTheory.Beal.Spectral

theorem no_five_prime_power {p q k r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : 5 ∣ q-1) (hk : 0 < k) (hr : r.Prime) (hl : 5 < r) (hrp : r ∣ p-1) :
    repunit p 5 ≠ (q^k)^r := by
  intro he
  have hq : 5 < q := by have := hq.two_le; omega
  have hy := hq.trans_le (Nat.le_self_pow hk.ne' q)
  have hyp : q^k < p := by
    by_contra! h
    exact not_le_of_gt (value_small hp.one_lt he).1
      ((Nat.pow_le_pow_right hp.pos hl.le).trans (Nat.pow_le_pow_left h _))
  have hco : Nat.Coprime 5 q := Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)
  apply Pent247838.no_five hp hy hyp (hco.pow_right k) hr (by have := hr.eq_two_or_odd; omega) hrp
  norm_num [repunit,sum_range_succ] at he
  linarith only [he]

theorem tiny : Tiny := by
  intro p n q k r hp _ h35 hq hd hk hr hl hrp
  rcases h35 with rfl|rfl
  · exact no_three_prime_power hp hq hd hk hr hl
  · exact no_five_prime_power hp hq hd hk hr hl hrp

theorem of_spectral_alone (hs : SpectralInequality) :
    ∀ k : ℕ, 0 < k → (sigma 1 (sigma 1 k)).Prime →
    (∃ S : Finset ℕ, (∀ p ∈ S, IsMersennePrime p) ∧ k = ∏ p ∈ S, p) ∧
      IsMersennePrime (sigma 1 (sigma 1 k)) := of_spectral_tiny hs tiny

end OMA.S_oeis_a247838
#print axioms Pent247838.no_five
#print axioms OMA.S_oeis_a247838.tiny
#check OMA.S_oeis_a247838.of_spectral_alone
#print axioms OMA.S_oeis_a247838.of_spectral_alone
