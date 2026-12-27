import A247838.Sieve
namespace OMA.S_oeis_a247838
open Finset

lemma value_small {p n q b : ℕ} (hp : 1 < p) (he : repunit p n = q^b) :
    q^b < p^n ∧ q^b ≤ 2 * p^(n-1) := by
  have h := repunit_identity (n := n) hp
  rw [he] at h
  have hx := Nat.le_mul_of_pos_right (q^b) (show 0 < p-1 by omega)
  refine ⟨by omega, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
  by_cases hn : n = 0
  · rw [hn,pow_zero] at h
    omega
  calc
    _ ≤ p^n := by omega
    _ = p^(n-1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ p^(n-1) * (2*(p-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma base_order {p q n b : ℕ} (hp : p.Prime) (hb : b.Prime) (hn : 2 ≤ n)
    (he : repunit p n = q^b) (h1 : (q : ZMod p) ≠ 1) : b ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpow : (q : ZMod p)^b = 1 := by
    rw [← Nat.cast_pow,← he,show n = n-1+1 by omega]
    simp [repunit,sum_range_succ']
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have horder := (hb.eq_one_or_self_of_dvd _ hd).resolve_left
    (fun h ↦ h1 (orderOf_eq_one_iff.mp h))
  have h0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow hb.ne_zero] at hpow
    exact zero_ne_one hpow
  rw [← horder]
  apply orderOf_dvd_iff_pow_eq_one.mpr
  simpa using FiniteField.pow_card_sub_one_eq_one (q : ZMod p) h0

lemma order_large {p q n b : ℕ} (hp : p.Prime) (hb : b.Prime) (hn : 2 ≤ n)
    (hnb : n ≤ b) (hq : 1 < q) (he : repunit p n = q^b) : b ∣ p-1 := by
  apply base_order hp hb hn he
  intro h
  have hv := (value_small hp.one_lt he).1
  have hqp : q < p := by
    by_contra! h'
    exact (not_le_of_gt hv)
      ((Nat.pow_le_pow_right hp.pos hnb).trans (Nat.pow_le_pow_left h' _))
  have hh := (ZMod.natCast_eq_natCast_iff q 1 p).mp (by simpa using h)
  unfold Nat.ModEq at hh
  rw [Nat.mod_eq_of_lt hqp,Nat.mod_eq_of_lt hp.one_lt] at hh
  omega

lemma not_one {p q n b : ℕ} (hp : p.Prime) (hb : 1 < b) (hn : 2 ≤ n)
    (hq : 1 < q) (he : repunit p n = q^b) (hsize : b*q ≤ p^2) : (q : ZMod p) ≠ 1 := by
  intro hone
  have hd : p ∣ q-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega),Nat.cast_one,hone,sub_self]
  obtain ⟨k,hk⟩ := hd
  have hqk : q = p*k+1 := by omega
  have hbk : b*k < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [hqk] at hsize
    linarith only [hsize,hb]
  have hr (j : ℕ) : repunit p (j+1) = 1+p*repunit p j := by
    simp [repunit, sum_range_succ', mul_sum, mul_comm, add_comm, pow_succ]
  have hid : repunit p (n-1) = k * repunit q b := by
    have hg := repunit_identity (n := b) hq
    rw [← he, hk] at hg
    have hr' := hr (n-1)
    rw [Nat.sub_add_cancel (by omega)] at hr'
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linarith only [hg,hr']
  have hc := congrArg (fun t : ℕ ↦ (t : ZMod p)) hid
  have hz : (repunit p (n-1) : ZMod p) = 1 := by
    rw [show n-1=n-2+1 by omega,hr]; simp
  rw [hz,Nat.cast_mul] at hc
  have hc' : (repunit q b : ZMod p) = b := by simp [repunit,hone]
  rw [hc',mul_comm] at hc
  have hmod : b*k ≡ 1 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hc.symm)
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt hbk,Nat.mod_eq_of_lt hp.one_lt] at hmod
  exact hb.ne' (Nat.eq_one_of_dvd_one ⟨k,hmod.symm⟩)

theorem no_cube_seven {p q : ℕ} (hp : 1 < p) : repunit p 7 ≠ q^3 := by
  intro he
  by_cases h : p = 2
  · subst p
    rw [show repunit 2 7 = 127 by decide] at he
    by_cases hq : q ≤ 5
    · have := Nat.pow_le_pow_left hq 3
      omega
    · have := Nat.pow_le_pow_left (show 6 ≤ q by omega) 3
      omega
  let a := 9*p^2+3*p+2
  have h1 : a^3 < 9^3 * repunit p 7 := by
    have h' : 9^3 * repunit p 7 = a^3 + (721+693*p+567*p^2+378*p^3) := by
      norm_num [a,repunit,sum_range_succ]
      ring
    omega
  have h2 : 9^3 * repunit p 7 < (a+1)^3 := by
    obtain ⟨r,hr⟩ : ∃ r, p = r+3 := ⟨p-3, by omega⟩
    have h' : (a+1)^3 = 9^3 * repunit p 7 + (7560+17334*r+10773*r^2+2700*r^3+243*r^4) := by
      norm_num [a,hr,repunit,sum_range_succ]
      ring
    omega
  rw [he,← mul_pow] at h1 h2
  rcases le_or_gt (9*q) a with h'|h'
  · exact (not_le_of_gt h1) (Nat.pow_le_pow_left h' _)
  · exact (not_le_of_gt h2) (Nat.pow_le_pow_left h' _)

theorem no_cube_eleven {p q : ℕ} (hp : p.Prime) (hlim : p < 68921) :
    repunit p 11 ≠ q^3 := by
  intro he
  by_cases h : p < 20
  · have h' := (smallcert ⟨p-2,by have := hp.two_le; omega⟩).1
    simpa [Nat.sub_add_cancel hp.two_le] using
      (gap_sound (by omega) h' q) (by simpa [Nat.sub_add_cancel hp.two_le] using he)
  have h7 := residue (by decide : 0 < 7) (by decide) (s := [0,6])
    (by unfold allowed; decide +kernel) he
  have h9 := residue (by decide : 0 < 9) (by decide) (s := [0,7,8])
    (by unfold allowed; decide +kernel) he
  have h13 := residue (by decide : 0 < 13) (by decide) (s := [0,5,8,12])
    (by unfold allowed; decide +kernel) he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h7 h9 h13
  have hh7 := h7.resolve_left (nonzero_mod hp (by decide) (by omega))
  have hh9 := h9.resolve_left (nonzero_mod hp (by decide) (by omega))
  have hh13 := h13.resolve_left (nonzero_mod hp (by decide) (by omega))
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have cert : ∀ i : Fin 126, i.val%7=6 → (i.val%9=7 ∨ i.val%9=8) → i.val%2=1 →
      i.val ∈ ([97,125] : List ℕ) := by decide +kernel
  have hr : p%126 ∈ ([97,125] : List ℕ) := by
    apply cert ⟨p%126, Nat.mod_lt _ (by decide)⟩ <;> dsimp only
    · rwa [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 126)]
    · rwa [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 126)]
    · rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 126)]
  have hs := cube11cert ⟨p/126,by omega⟩ _ hr
  dsimp only at hs
  rw [show 126*(p/126)+p%126=p by omega] at hs
  exact gap_sound hp.one_lt (hs (by simpa using hh13)) q he

theorem no_cube_thirteen {p q : ℕ} (hp : p.Prime) (hlim : p < 2858) :
    repunit p 13 ≠ q^3 := by
  intro he
  by_cases h : p < 20
  · have h' := (smallcert ⟨p-2,by have := hp.two_le; omega⟩).2.1
    dsimp only at h'
    rw [Nat.sub_add_cancel hp.two_le] at h'
    exact gap_sound hp.one_lt h' q he
  have h9 := residue (by decide : 0 < 9) (by decide) (s := [0,2,5,8])
    (by unfold allowed; decide +kernel) he
  have h19 := residue (by decide : 0 < 19) (by decide) (s := [0,6,7,8,11,12,16,18])
    (by unfold allowed; decide +kernel) he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h9
  have hh9 := h9.resolve_left (nonzero_mod hp (by decide) (by omega))
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have hs := cube13cert ⟨p/6,by omega⟩
  dsimp only at hs
  rw [show 6*(p/6)+5=p by omega] at hs
  exact gap_sound hp.one_lt (hs h19) q he

end OMA.S_oeis_a247838
