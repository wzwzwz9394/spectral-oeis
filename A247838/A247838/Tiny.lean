import A247838.Seven
import A247838.SpectralCase
namespace OMA.S_oeis_a247838
open ArithmeticFunction OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral

/-- The only remaining small-exponent input. The prime exponent is strictly
larger than the repunit length, and the base is an odd prime one modulo it. -/
def Tiny : Prop := ∀ p n q k r : ℕ, p.Prime → Odd p → (n=3 ∨ n=5) → q.Prime → n ∣ q-1 →
    0 < k → r.Prime → n < r → r ∣ p-1 → repunit p n ≠ (q^k)^r

theorem no_short (hTiny : Tiny) {p n q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n.Prime) (hl : 3 ≤ n) (hu : n < 7) (ho : Odd b) (hb : 3 ≤ b) :
    repunit p n ≠ q^b := by
  intro he
  have hop := Nat.odd_iff.mpr (odd_p hp hq hl hb he)
  have hdq := (repunit_dvd_pow_order hq (odd_q hp hq hl he) hp.one_lt hn.one_lt
    (show repunit p n ∣ q^b by rw [he])).2.2
  have hne := no_aligned hp hq hn hl hb he
  have hn35 : n=3 ∨ n=5 := by have := hn.eq_two_or_odd; omega
  obtain ⟨r,hpr,hd⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  obtain ⟨k,hk⟩ := hd
  have hk' : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
  have hqk : 1 < q^k := one_lt_pow₀ hq.one_lt hk'.ne'
  rw [hk,Nat.mul_comm r k,pow_mul] at he
  have hr2 : r ≠ 2 := by
    intro hr
    subst r
    exact ho.not_two_dvd_nat ⟨k,hk⟩
  have hrn : r ≠ n := by
    intro hr
    subst r
    exact hne ⟨k,hk⟩
  have hr3 : r ≠ 3 := by
    intro hr
    have h5 : n = 5 := by omega
    subst n
    subst r
    exact no_cube_five hp he
  have hnr : n < r := by have hd := hpr.two_le; have := hpr.eq_two_or_odd; omega
  exact hTiny p n q k r hp hop hn35 hq hdq hk' hpr hnr
    (order_large hp hpr hn.two_le hnr.le hqk he) he

theorem no_powers (g : Global Shape.Local) (hTiny : Tiny) {p n q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hn : n.Prime) (hl : 3 ≤ n)
    (ho : Odd b) (hb : 3 ≤ b) : repunit p n ≠ q^b := by
  by_cases hs : n < 7
  · exact no_short hTiny hp hq hn hl hs ho hb
  by_cases h7 : n=7
  · subst n
    exact no_seven g hp hq ho hb
  have hl' : 11 ≤ n := by
    have h9 : n ≠ 9 := fun h ↦ (by decide : ¬ Nat.Prime 9) (h ▸ hn)
    have := hn.eq_two_or_odd
    omega
  by_cases h3 : b=3
  · subst b
    exact no_cubes_long g hp hq hn hl'
  exact no_mids_long g hp hq hn hl' ho (by have := Nat.odd_iff.mp ho; omega)

theorem of_spectral_tiny (hs : SpectralInequality) (hTiny : Tiny) :
    ∀ k : ℕ, 0 < k → (sigma 1 (sigma 1 k)).Prime →
    (∃ S : Finset ℕ, (∀ p ∈ S, IsMersennePrime p) ∧ k = ∏ p ∈ S, p) ∧
      IsMersennePrime (sigma 1 (sigma 1 k)) := by
  apply of_spectral hs
  intro p n q b hp hn hl hq ho hb he
  exact (no_powers (global_of_spectral hs localBridge) hTiny hp hq hn hl ho hb he).elim

end OMA.S_oeis_a247838
#check OMA.S_oeis_a247838.of_spectral_tiny
#print axioms OMA.S_oeis_a247838.no_short
#print axioms OMA.S_oeis_a247838.of_spectral_tiny
