import A247838.Advanced
import A247838.Edges

/-!
A247838, reducing the original statement to the cyclic estimate and the small
Nagell–Ljunggren input. The Goormaghtigh step is proved here without using any
classification, explicit computation bound from the literature or conjecture.
-/
namespace OMA.S_oeis_a247838
open Finset ArithmeticFunction

set_option maxRecDepth 2048 in
set_option exponentiation.threshold 1024 in
lemma no_high_pair (hh : CyclicEstimate) {q x y m n : ℕ}
    (hx : Rep q x m) (hy : Rep q y n) (hxy : x < y) (hn : 17 ≤ n) (hm : 23 ≤ m) :
    False := by
  have hnm := reversed_lengths hx hy hxy
  have hmpr := hx.2.1
  have hnpr := hy.2.1
  have split : separated x m n = true → False :=
    fun hs ↦ separated_sound hx.1.one_lt hs (hx.2.2.2.trans hy.2.2.2.symm)
  by_cases hx2 : x = 2
  · subst x
    have hm119 : m < 119 := by
      by_contra! h
      have hM : 2^36 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) (by omega)
      have hc := pair_cap hh hx hy hxy hn hm hM (by decide : 0 < 1) (one_dvd _) (one_dvd _)
      apply not_le_of_gt hc
      exact (show (41:ℕ)^96 ≤ 2^(119*5-80)*1^192 by decide +kernel).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    exact split (certTwo m (lengths_mem hmpr (by omega) hm119) n
      (lengths_mem hnpr hn (by omega)) hm hnm)
  have hx3 : 3 ≤ x := by have := hx.1.two_le; omega
  have hM : 2^36 ≤ x^m := (show (2:ℕ)^36 ≤ 3^23 by decide).trans
    ((Nat.pow_le_pow_left hx3 _).trans (Nat.pow_le_pow_right hx.1.pos hm))
  have hxo := hx.1.eq_two_or_odd.resolve_left hx2
  have hyo := hy.1.eq_two_or_odd.resolve_left (by omega)
  have hc := pair_cap hh hx hy hxy hn hm hM (by decide : 0 < 2)
    (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
  have gate {u v : ℕ} (h : 41^96 ≤ u^(v*5-80)*2^192) (hu : u ≤ x) (hv : v ≤ m) :
      False := by
    apply not_le_of_gt hc
    exact h.trans (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right hx.1.pos (by omega))))
  have hm59 : m < 59 := by
    by_contra! h
    exact gate (by decide) hx3 h
  have hml := mids_mem hmpr (by omega) hm59
  have hnl := mids_mem hnpr hn (by omega)
  have hi : 2*((x-3)/2)+3 = x := by omega
  by_cases hm29 : 29 ≤ m
  · have hx32 : x < 32 := by by_contra! h; exact gate (by decide) h hm29
    have hs := certOdd ⟨(x-3)/2, by omega⟩ m hml n hnl hm29 hnm
    dsimp only at hs
    rw [hi] at hs
    exact split hs
  have hx592 : x < 592 := by by_contra! h; exact gate (by decide) h hm
  simp [mids] at hml hnl
  have hm23 : m = 23 := by omega
  have hn' : n = 17 ∨ n = 19 := by omega
  apply split
  rw [hm23]
  let i : Fin 295 := ⟨(x-3)/2,by omega⟩
  have hx' : x = 2*i.val+3 := hi.symm
  rw [hx']
  rcases hn' with h | h
  · rw [h]; exact cert23lo i
  · rw [h]; exact cert23hi i

lemma compressed_edge {q : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} (hs : ∀ p ∈ S, Rep q p (f p))
    (a b : ℕ) (h : ∀ {x y}, 1 < x → repunit x b ≠ repunit y a) :
    ∃ c : ℕ, ∀ p ∈ S, f p = a ∨ f p = b → f p = c := by
  by_cases hex : ∃ y ∈ S, f y = a
  · obtain ⟨y,hy,hyf⟩ := hex
    refine ⟨a, ?_⟩
    intro x hx h'
    rcases h' with ha | hb
    · exact ha
    exfalso
    apply h (x := x) (y := y) (hs x hx).1.one_lt
    rw [← hb, ← hyf, (hs x hx).2.2.2, (hs y hy).2.2.2]
  refine ⟨b, ?_⟩
  intro x hx h'
  exact h'.resolve_left (fun he ↦ hex ⟨x,hx,he⟩)

lemma pair_forced (hh : CyclicEstimate) {q e : ℕ} (S : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ S, Rep q p (f p)) (hcard : S.card = e) (he : 4 ≤ e)
    (hep : (e+1).Prime) (h5 : e = 4 → ∀ p ∈ S, f p ≠ 5)
    (hr : (repunit q (e+1)).Prime) : False := by
  obtain ⟨a,ha⟩ := compressed_edge hs 3 11 no_3_11
  obtain ⟨b,hb⟩ := compressed_edge hs 7 13 no_7_13
  have h19 : e = 4 → ∀ p ∈ S, f p ≠ 19 := by
    intro he4 p hp h
    have hrep := (hs p hp).2.2.2
    rw [h] at hrep
    rw [he4] at hr
    exact no_5_19 (hs p hp).1.one_lt hrep hr
  have he6 : e = 4 ∨ 6 ≤ e := by have := hep.eq_two_or_odd; omega
  have him : (S.image f).card = e := by
    refine Eq.trans (card_image_iff.mpr ?_) hcard
    intro x hx y hy heq
    change f x = f y at heq
    rcases lt_trichotomy x y with h | h | h
    · have := reversed_lengths (hs x hx) (hs y hy) h
      omega
    · exact h
    · have := reversed_lengths (hs y hy) (hs x hx) h
      omega
  let W : Finset ℕ := if e = 4 then {a,b} else {5,a,b}
  let Z := if e = 4 then insert 17 W else insert 19 (insert 17 W)
  have hab : ({a,b} : Finset ℕ).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hW : W.card + 2 ≤ e := by
    unfold W
    split
    · omega
    · have := card_insert_le 5 ({a,b} : Finset ℕ); omega
  have hZ : Z.card < e := by
    unfold Z
    split
    · have := card_insert_le 17 W; omega
    · have h1 := card_insert_le 17 W
      have h2 := card_insert_le 19 (insert 17 W)
      have h3 := card_insert_le 5 ({a,b} : Finset ℕ)
      have h4 : W.card ≤ 3 := by unfold W; split <;> omega
      omega
  have low (p) (hp : p ∈ S) (hl : f p < 23) :
      f p ∈ W ∨ f p = 17 ∨ (f p = 19 ∧ e ≠ 4) := by
    have hall : ∀ d : Fin 23, d.val.Prime → 3 ≤ d.val →
        d.val = 3 ∨ d.val = 5 ∨ d.val = 7 ∨ d.val = 11 ∨
        d.val = 13 ∨ d.val = 17 ∨ d.val = 19 := by decide +kernel
    have hh' := hall ⟨f p,hl⟩ (hs p hp).2.1 (hs p hp).2.2.1
    dsimp only at hh'
    have a' := ha p hp
    have b' := hb p hp
    have h5' := fun h ↦ h5 h p hp
    have h19' := fun h ↦ h19 h p hp
    unfold W
    split <;> simp only [mem_insert,mem_singleton] <;> omega
  have hex : ∃ x ∈ S, 23 ≤ f x := by
    by_contra! h
    have sub : S.image f ⊆ Z := by
      intro d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      have ht := low p hp (h p hp)
      unfold Z
      split <;> simp only [mem_insert] <;> tauto
    have := card_le_card sub
    omega
  obtain ⟨x,hx,hx23⟩ := hex
  have hex' : ∃ y ∈ S, y ≠ x ∧ 17 ≤ f y := by
    by_contra! h
    have sub : S.image f ⊆ insert (f x) W := by
      intro d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      rw [mem_insert]
      by_cases hp' : p = x
      · exact .inl (congrArg f hp')
      · have hf := h p hp hp'
        exact .inr ((low p hp (by omega)).resolve_right (by omega))
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
  obtain ⟨y,hy,hyx,hy17⟩ := hex'
  rcases lt_or_gt_of_ne hyx with h | h
  · have := reversed_lengths (hs y hy) (hs x hx) h
    exact no_high_pair hh (hs y hy) (hs x hx) h (by omega) (by omega)
  · exact no_high_pair hh (hs x hx) (hs y hy) h hy17 hx23

theorem stronger (hh : CyclicEstimate) (hsmall : Residual) :
    ∀ k : ℕ, 0 < k → (sigma 1 (sigma 1 k)).Prime →
    (∃ S : Finset ℕ, (∀ p ∈ S, IsMersennePrime p) ∧ k = ∏ p ∈ S, p) ∧
      IsMersennePrime (sigma 1 (sigma 1 k)) := by
  intro k hk hr
  obtain ⟨q,e,hq,he,hs⟩ := prime_pow_of_sigma_prime hr
  by_cases hq2 : q = 2
  · subst q
    refine ⟨pow_two_case k e hk hs, hr, e+1, ?_⟩
    rw [hs]
    have := sigma_two_pow e
    omega
  exfalso
  have hodd := hq.eq_two_or_odd'.resolve_left hq2
  rw [hs] at hr
  have he2 : 2 ≤ e := by
    by_contra! h
    rw [show e = 1 by omega, sigma_one_apply_prime_pow hq, geom_sum_two] at hr
    have hd := (hodd.add_odd odd_one).two_dvd
    have := hq.two_le
    rcases hr.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  obtain ⟨he4,hcard,hall⟩ :=
    representations hk hq hodd he2 hs hr (simple_of_cyclic hh hsmall hq)
  obtain ⟨hep,hcop⟩ := output_length hq he2 hr
  rw [sigma_one_apply_prime_pow hq] at hr
  apply pair_forced hh k.primeFactors (fun p ↦ k.factorization p + 1)
    hall hcard he4 hep _ hr
  intro heq p hp h
  obtain ⟨_,_,_,hd⟩ := factor_data hk hq hodd hs hp
  apply (hep.coprime_iff_not_dvd.mp hcop)
  change k.factorization p + 1 = 5 at h
  rw [heq]
  rw [h] at hd
  exact hd

end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.no_3_11
#print axioms OMA.S_oeis_a247838.no_7_13
#print axioms OMA.S_oeis_a247838.no_5_19
#print axioms OMA.S_oeis_a247838.no_high_pair
#print axioms OMA.S_oeis_a247838.stronger
