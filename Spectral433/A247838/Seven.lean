import A247838.Cases
namespace OMA.S_oeis_a247838
open OAI.NumberTheory.Beal.Cyclic

theorem no_five_seven (g : Global Shape.Local) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    repunit p 7 ≠ q^5 := by
  intro he
  have h := cap_five g hp hq (by decide) (by decide) he
  have hlim : p < 181585 := limit_base hp.pos h (w := 23) (by decide) (by decide)
  by_cases h20 : p < 20
  · have h' := (smallcert ⟨p-2,by have := hp.two_le; omega⟩).2.2
    dsimp only at h'
    rw [Nat.sub_add_cancel hp.two_le] at h'
    exact gap_sound hp.one_lt h' q he
  have hsize : 5*q ≤ p^2 := by
    by_contra! hs
    have hle : (5*q)^5 ≤ (p^2)^5 := calc
      _ = 5^5*q^5 := by rw [mul_pow]
      _ ≤ 5^5*(2*p^6) := Nat.mul_le_mul_left _ (value_small hp.one_lt he).2
      _ = 6250*p^6 := by ring
      _ ≤ p^4*p^6 := Nat.mul_le_mul_right _ ((show (6250:ℕ) ≤ 20^4 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by ring
    exact (not_le_of_gt (Nat.pow_lt_pow_left hs (by decide))) hle
  have horder := base_order hp (by decide) (by decide) he
    (not_one hp (by decide) (by decide) hq.one_lt he hsize)
  have h25 := residue (by decide : 0 < 25) (by decide) (s := [0,1,3,7,8,13,18,23,24])
    (by unfold allowed; decide +kernel) he
  have h11 := residue (by decide : 0 < 11) (by decide) (s := [0,7,9,10])
    (by unfold allowed; decide +kernel) he
  have h31 := residue (by decide : 0 < 31) (by decide)
    (s := [0,4,5,6,9,11,13,14,15,18,25,26,30])
    (by unfold allowed; decide +kernel) he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h25 h11
  have h25' : p%25=1 := by omega
  have hh11 := h11.resolve_left (nonzero_mod hp (by decide) (by omega))
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have cert : ∀ i : Fin 550, i.val%25=1 → (i.val%11=7 ∨ i.val%11=9 ∨ i.val%11=10) →
      i.val%2=1 → i.val ∈ ([51,251,351] : List ℕ) := by decide +kernel
  have hr : p%550 ∈ ([51,251,351] : List ℕ) := by
    apply cert ⟨p%550, Nat.mod_lt _ (by decide)⟩ <;> dsimp only
    · rwa [Nat.mod_mod_of_dvd _ (by decide : 25 ∣ 550)]
    · rwa [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 550)]
    · rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 550)]
  have hs := five7cert ⟨p/550,by omega⟩ _ hr
  dsimp only at hs
  rw [show 550*(p/550)+p%550=p by omega] at hs
  exact gap_sound hp.one_lt (hs h31) q he

theorem no_higher_seven (g : Global Shape.Local) {p q b : ℕ} (hp : p.Prime)
    (hq : q.Prime) (ho : Odd b) (hb : 11 ≤ b) : repunit p 7 ≠ q^b := by
  intro he
  have h := cap_eleven g hp hq hb he
  have hlim : p < 6026 := limit_base hp.pos h (w := 64) (by decide) (by decide)
  have hdq := (repunit_dvd_pow_order hq (odd_q hp hq (by decide) he) hp.one_lt
    (by decide) (show repunit p 7 ∣ q^b by rw [he])).2.2
  have hq29 : 29 ≤ q := by
    by_contra! h'
    have hh : ∀ i : Fin 29, i.val.Prime → 7 ∣ i.val-1 → False := by decide +kernel
    exact hh ⟨q,h'⟩ hq hdq
  have hb16 : b < 16 := by
    by_contra! h'
    have hh : (29:ℕ)^16 ≤ 2*6026^6 := calc
      _ ≤ q^b := (Nat.pow_le_pow_left hq29 _).trans (Nat.pow_le_pow_right hq.pos h')
      _ ≤ 2*p^6 := (value_small hp.one_lt he).2
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlim.le _)
    exact (by decide : ¬ (29:ℕ)^16 ≤ 2*6026^6) hh
  have hob := Nat.odd_iff.mp ho
  by_cases h15 : b=15
  · subst b
    exact no_cube_seven (q:=q^5) hp.one_lt (by rw [he,←pow_mul])
  have hcases : b=11 ∨ b=13 := by omega
  have hpr : b.Prime := by rcases hcases with rfl|rfl <;> decide
  have horder := order_large hp hpr (by decide) (by omega) hq.one_lt he
  have hop := odd_p hp hq (by decide) (by omega) he
  have hl := hp.two_le
  obtain ⟨i,hil,hi⟩ : ∃ i < 274, p = 2*b*(i+1)+1 := by
    refine ⟨(p-1)/(2*b)-1, ?_, ?_⟩ <;> rcases hcases with rfl|rfl <;> omega
  have h' := higher7cert b (by simpa using hcases) ⟨i,hil⟩
  dsimp only at h'
  rw [← hi] at h'
  exact gap_sound hp.one_lt h' q he

theorem no_seven (g : Global Shape.Local) {p q b : ℕ} (hp : p.Prime)
    (hq : q.Prime) (ho : Odd b) (hb : 3 ≤ b) : repunit p 7 ≠ q^b := by
  by_cases h : 11 ≤ b
  · exact no_higher_seven g hp hq ho h
  have hcases : b=3 ∨ b=5 ∨ b=7 ∨ b=9 := by have := Nat.odd_iff.mp ho; omega
  rcases hcases with rfl|rfl|rfl|rfl
  · exact no_cube_seven hp.one_lt
  · exact no_five_seven g hp hq
  · exact fun he ↦ no_aligned hp hq (by decide) (by decide) (by decide) he dvd_rfl
  · exact fun he ↦ no_cube_seven (q:=q^3) hp.one_lt (by rw [he,←pow_mul])

end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.no_seven
