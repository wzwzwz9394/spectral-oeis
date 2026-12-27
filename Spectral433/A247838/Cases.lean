import A247838.Congruence
import A247838.ExtraRates
namespace OMA.S_oeis_a247838
open OAI.NumberTheory.Beal.Cyclic

/- The next two lemmas are from @Air-crypto,
open-math-agents/reductions/oeis-a247838.R1.H2.R2.lean at e968926c1fa,
Apache-2.0. -/
private lemma odd_pow_add_one_factor {q : ℕ} (hq : Odd q) (b : ℕ) :
    ∃ r : ℕ, Odd r ∧ q ^ (2 * b + 1) + 1 = (q + 1) * r := by
  induction b with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ b ih =>
    obtain ⟨r, hr, he⟩ := ih
    have hminus : Even (q - 1) := by
      obtain ⟨a, ha⟩ := hq
      refine ⟨a, ?_⟩
      omega
    refine ⟨q ^ (2 * b + 1) * (q - 1) + r, (hminus.mul_left _).add_odd hr, ?_⟩
    obtain ⟨a, ha⟩ : ∃ a, q = a + 1 := ⟨q-1, by have := hq.pos; omega⟩
    calc
      q ^ (2 * (b+1) + 1) + 1 =
          q ^ (2 * b + 1) * ((q + 1) * (q - 1)) + (q ^ (2 * b + 1) + 1) := by
        rw [show 2 * (b+1) + 1 = (2*b+1) + 2 by omega, pow_add]
        simp [ha]
        ring
      _ = _ := by rw [he]; ring

private lemma mersenne_power_exponent_one {q b d : ℕ} (hq : 1 < q) (ho : Odd q)
    (hd : 2 ≤ d) (h : q ^ b + 1 = 2 ^ d) : b = 1 := by
  rcases Nat.even_or_odd b with he | ho'
  · exfalso
    obtain ⟨u, hu⟩ := he
    have hmod : (q : ZMod 4)^2 = 1 := by
      obtain ⟨i, hi⟩ := ho
      have hqeq : (q : ZMod 4) = 2 * (i : ZMod 4) + 1 := by
        simpa using congrArg (fun z : ℕ => (z : ZMod 4)) hi
      rw [hqeq]
      calc
        ((2 : ZMod 4) * i + 1) ^ 2 = 1 + 4 * ((i : ZMod 4) ^ 2 + i) := by ring
        _ = 1 := by rw [show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero]
    have hh := congrArg (fun n : ℕ => (n : ZMod 4)) h
    push_cast at hh
    have hright : (2 : ZMod 4)^d = 0 := by
      rw [show d = 2 + (d - 2) by omega, pow_add, show (2 : ZMod 4)^2 = 0 by decide, zero_mul]
    rw [hright, show b = 2*u by omega, pow_mul, hmod, one_pow] at hh
    exact (show (1 : ZMod 4) + 1 ≠ 0 by decide) hh
  · obtain ⟨u, hu⟩ := ho'
    obtain ⟨r, hr, hre⟩ := odd_pow_add_one_factor ho u
    rw [hu, hre] at h
    obtain ⟨v, hv, hrv⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (h ▸ dvd_mul_left r (q+1))
    have : v = 0 := by
      by_contra hv0
      exact hr.not_two_dvd_nat (hrv ▸ dvd_pow_self 2 hv0)
    rw [this, pow_zero] at hrv
    have hqp : q ^ b = q := by
      rw [← hu, hrv, mul_one] at hre
      omega
    exact Nat.pow_right_injective hq (by simpa using hqp)

lemma odd_q {p n q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 3 ≤ n)
    (he : repunit p n = q^b) : Odd q := by
  apply hq.eq_two_or_odd'.resolve_left
  intro h
  subst q
  rw [show n = n-2+2 by omega] at he
  have := A247838_key hp.one_lt he
  omega

lemma odd_p {p n q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 3 ≤ n)
    (hb : 3 ≤ b) (he : repunit p n = q^b) : p%2 = 1 := by
  apply hp.eq_two_or_odd.resolve_left
  intro h
  subst p
  have hr := repunit_identity (n:=n) hp.one_lt
  rw [he,show (2:ℕ)-1=1 by decide,mul_one] at hr
  have := mersenne_power_exponent_one hq.one_lt (odd_q hp hq hn he)
    (show 2 ≤ n by omega) (by omega : q^b+1=2^n)
  omega

lemma no_aligned {p n q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : n.Prime)
    (hn3 : 3 ≤ n) (hb : 3 ≤ b) (he : repunit p n = q^b) : ¬ n ∣ b := by
  intro hd
  have hdq := (repunit_dvd_pow_order hq (odd_q hp hq hn3 he) hp.one_lt hn.one_lt
    (show repunit p n ∣ q^b by rw [he])).2.2
  obtain ⟨k,hk⟩ := hd
  have hk' : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega)
  have hqk : 1 < q^k := one_lt_pow₀ hq.one_lt hk'.ne'
  have he' := he
  rw [hk,Nat.mul_comm n k,pow_mul] at he'
  have horder := order_large hp hn hn.two_le le_rfl hqk he'
  have hp1 : (p : ZMod n) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr horder
    rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have hdiv : n ∣ q^b := by
    rw [← he,← ZMod.natCast_eq_zero_iff]
    simp [repunit,hp1]
  have h := (Nat.prime_dvd_prime_iff_eq hn hq).mp (hn.dvd_of_dvd_pow hdiv)
  have := Nat.le_of_dvd (show 0 < q-1 by have := hq.one_lt; omega) hdq
  omega

lemma limit_base {p n K t w : ℕ} (hp : 0 < p) (h : p^n < K)
    (ht : K ≤ t^w) (hw : w ≤ n) : p < t := by
  by_contra! h'
  exact (not_le_of_gt h) (ht.trans
    ((Nat.pow_le_pow_left h' _).trans (Nat.pow_le_pow_right hp hw)))

lemma limit_exp {p n K t w : ℕ} (hp : 0 < p) (h : p^n < K)
    (ht : K ≤ t^w) (hw : t ≤ p) : n < w := by
  by_contra! h'
  exact (not_le_of_gt (limit_base hp h ht h')) hw

theorem no_cubes_long (g : Global Shape.Local) {p n q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n.Prime) (hl : 11 ≤ n) : repunit p n ≠ q^3 := by
  intro he
  have h := cap_three g hp hq (by omega) he
  have hbound := limit_exp hp.pos h (show 41^15 ≤ (2:ℕ)^83 by decide) hp.two_le
  by_cases h11 : n=11
  · subst n
    exact no_cube_eleven hp (limit_base hp.pos h (w := 5) (by decide) (by decide)) he
  by_cases h13 : n=13
  · subst n
    exact no_cube_thirteen hp (limit_base hp.pos h (w := 7) (by decide) (by decide)) he
  have hc : ∀ i : Fin 89, i.val.Prime → 11 ≤ i.val → i.val ≠ 11 → i.val ≠ 13 →
      17 ≤ i.val ∧ i.val ∈ primes17 := by decide +kernel
  obtain ⟨h17,hs⟩ := hc ⟨n,by omega⟩ hn hl h11 h13
  change 17 ≤ n at h17
  have hlim : p < 159 := limit_base hp.pos h (w := 11) (by decide) (by omega)
  have h' := cube17cert n hs ⟨p-2, by omega⟩
  dsimp only at h'
  rw [Nat.sub_add_cancel hp.two_le] at h'
  exact gap_sound hp.one_lt (h' h) q he

theorem no_mids_long (g : Global Shape.Local) {p n q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n.Prime) (hl : 11 ≤ n) (ho : Odd b) (hb : 5 ≤ b) : repunit p n ≠ q^b := by
  intro he
  have h := cap_five g hp hq (by omega) hb he
  have hbound := limit_exp hp.pos h (show 41^75 ≤ (2:ℕ)^439 by decide +kernel) hp.two_le
  have hlim : p < 159 := limit_base hp.pos h (w := 55) (by decide) (by omega)
  have hdq := (repunit_dvd_pow_order hq (odd_q hp hq (by omega) he) hp.one_lt hn.one_lt
    (show repunit p n ∣ q^b by rw [he])).2.2
  have hq12 : 12 ≤ q := by
    have := Nat.le_of_dvd (show 0 < q-1 by have := hq.one_lt; omega) hdq
    omega
  have hb23 : b < 23 := by
    by_contra! h'
    have hs : (12^23:ℕ)^8 < 41^75 * 159^33 := by
      calc
        _ ≤ (q^b)^8 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hq12 _).trans
          (Nat.pow_le_pow_right hq.pos h')) _
        _ < (p^n)^8 := Nat.pow_lt_pow_left (value_small hp.one_lt he).1 (by decide)
        _ = p^(8*n-33) * p^33 := by
          rw [← pow_mul,Nat.mul_comm n 8,← pow_add,Nat.sub_add_cancel (by omega)]
        _ ≤ _ := Nat.mul_le_mul h.le (Nat.pow_le_pow_left hlim.le _)
    exact (by decide +kernel : ¬ (12^23:ℕ)^8 < 41^75 * 159^33) hs
  have hc : ∀ i : Fin 59, i.val.Prime → 11 ≤ i.val → i.val ∈ primes11 := by decide +kernel
  have hc' : ∀ i : Fin 23, i.val%2=1 → 5 ≤ i.val → i.val ∈ odds5 := by decide +kernel
  have hodd := odd_p hp hq (by omega) (by omega) he
  have h' := mids11cert ⟨(p-3)/2,by omega⟩ n (hc ⟨n,by omega⟩ hn hl)
  dsimp only at h'
  rw [show 2*((p-3)/2)+3=p by have := hp.two_le; omega] at h'
  exact gap_sound hp.one_lt (h' h b (hc' ⟨b,hb23⟩ (Nat.odd_iff.mp ho) hb)) q he

end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.no_mids_long
