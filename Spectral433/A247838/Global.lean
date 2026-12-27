import A247838.Client
import A247838.Stronger

/-!
A247838. Conditional reduction to the precise openai/math interface plus
a lower bound for the remaining Nagell–Ljunggren parameters.
-/
namespace OMA.S_oeis_a247838
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber Real
open ArithmeticFunction (sigma)

lemma archimedean {X Y : ℤ} {x y H : ℕ}
    (hx : 0 < x) (hy : 0 < y) (ex : X.natAbs = x) (ey : Y.natAbs = y)
    (hX : x ≤ H) (hY : y ≤ H) :
    six.arch (X : ℂ) (Y : ℂ) ≤ 1/3 * log H + log 2 := by
  have hnx : ‖(X : ℂ)‖ = (x:ℝ) := by rw [← ex]; simp
  have hny : ‖(Y : ℂ)‖ = (y:ℝ) := by rw [← ey]; simp
  have hd : (2:ℝ) / six.d = 1/3 := by
    norm_num [d,k,s,Shape.n,show six ≠ four by decide, show six ≠ three by decide]
  have hh : 0 < (H:ℝ) := by exact_mod_cast (hx.trans_le hX)
  rw [arch, hnx, hny, hd]
  calc
    _ ≤ log ((H:ℝ)^((1:ℝ)/3) + (H:ℝ)^((1:ℝ)/3)) := by gcongr
    _ = _ := by
      rw [← two_mul, log_mul (by norm_num) (by positivity), log_rpow hh, add_comm]

lemma signed_estimate (g : Global Shape.Local) {X Y : ℤ} {x y H D u a t b : ℕ} {M j : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (ht : 0 < t)
    (ha : 6 ≤ a) (hcop : x.Coprime y) (hprod : x*y = D*u^a)
    (ex : X.natAbs = x) (ey : Y.natAbs = y) (hxy : X ≠ Y)
    (hX : x ≤ H) (hY : y ≤ H) (hh : 2^36 ≤ H)
    (hdiv : t^b ∣ (X-Y).natAbs) (hm : M ≤ (b : ℝ)) (hj : 0 ≤ j)
    (hv : six.Valid M j) :
    j * log ((t^b : ℕ) : ℝ) - 5/6 * log D ≤ 1/3 * log H + log 2 + 3.01 := by
  let A : ℝ := 1/3 * log H + log 2
  let U : Unit → Qbar := fun _ ↦ X
  let V : Unit → Qbar := fun _ ↦ Y
  have hf : six.Family U V := by
    have hX' : X ≠ 0 := by omega
    have hY' : Y ≠ 0 := by omega
    refine ⟨fun _ ↦ Int.cast_ne_zero.mpr hX', fun _ ↦ Int.cast_ne_zero.mpr hY',
      fun _ ↦ Int.cast_injective.ne hxy, ?_, ?_⟩
    · exact fun h ↦ False.elim ((show six ≠ three by decide) h)
    · intro σ i
      exact ⟨i,by simp [U,V]⟩
  have hA : 9 ≤ A := by
    have hlow : (2:ℝ)^36 ≤ H := by exact_mod_cast hh
    have he := log_le_log (by positivity) hlow
    rw [log_pow] at he
    norm_num at he
    unfold A
    linarith only [he, log_two_gt_d9]
  have hat (σ : Qbar →+* ℂ) (i : Unit) : six.arch (σ (U i)) (σ (V i)) ≤ A := by
    simp only [U,V,map_intCast]
    exact archimedean hx hy ex ey hX hY
  have hsum := ((HasPrimeSum.factorization (t^b)).const_mul j).sub
    ((HasPrimeSum.factorization D).const_mul (5/6))
  refine (Fiber.relaxed_bound g hv hf hsum hA hat ?_).trans (add_le_add le_rfl ?_)
  · intro p σ
    refine ⟨fun _ ↦ j * ((t^b).factorization p.val : ℝ) -
      5/6 * (D.factorization p.val : ℝ), ?_, ?_⟩
    · intro i
      simp only [U,V,map_intCast]
      exact prime_test hx hy hu ht ha hcop hprod ex ey hxy hdiv hm hj
    · simp
  · simpa using expense_bound

lemma to_power {B D H w : ℕ} {j : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hH : 0 < H) (hw : (w : ℝ) = 120*j)
    (h : j * log B - 5/6 * log D ≤ 1/3 * log H + log 2 + 3.01) :
    B^w < 41^120 * H^40 * D^100 := by
  have hr : (B:ℝ)^w < 41^120 * (H:ℝ)^40 * (D:ℝ)^100 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, log_pow, hw]
    push_cast
    linarith only [h, log41_bound]
  exact_mod_cast hr

theorem cyclic_of_global (g : Global Shape.Local) : CyclicEstimate := by
  intro x y H D u a t b hx hy hcop hX hY hlarge hu ht ha hb hprod hd
  have hd0 : D ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    exact (Nat.mul_pos hx hy).ne' hprod
  have hH0 : 0 < H := hx.trans_le hX
  have hB0 := pow_pos ht.pos b
  obtain ⟨X,Y,ex,ey,hxy,hdiv⟩ : ∃ X Y : ℤ, X.natAbs = x ∧ Y.natAbs = y ∧
      X ≠ Y ∧ t^b ∣ (X-Y).natAbs := by
    rcases hd with hd | ⟨hlt,hd⟩
    · refine ⟨x,-(y:ℤ),by simp,by simp,by omega,?_⟩
      rwa [show ((x:ℤ) - -(y:ℤ)).natAbs = x+y by omega]
    · refine ⟨x,y,by simp,by simp,by omega,?_⟩
      rwa [show ((x:ℤ) - (y:ℤ)).natAbs = y-x by omega]
  split
  · apply to_power (j := 11/24) hB0 (Nat.pos_of_ne_zero hd0) hH0 (by norm_num)
    exact signed_estimate g hx hy hu.pos ht.pos ha hcop hprod ex ey hxy hX hY hlarge
      hdiv (by exact_mod_cast (show 12 ≤ b by assumption)) (by norm_num) rate_twelve
  · apply to_power (j := 2/5) hB0 (Nat.pos_of_ne_zero hd0) hH0 (by norm_num)
    exact signed_estimate g hx hy hu.pos ht.pos ha hcop hprod ex ey hxy hX hY hlarge
      hdiv (by exact_mod_cast hb) (by norm_num) rate_three

theorem of_global (g : Global Shape.Local) (small : Residual) :
    ∀ k : ℕ, 0 < k → (sigma 1 (sigma 1 k)).Prime →
    (∃ S : Finset ℕ, (∀ p ∈ S, IsMersennePrime p) ∧ k = ∏ p ∈ S, p) ∧
      IsMersennePrime (sigma 1 (sigma 1 k)) :=
  stronger (cyclic_of_global g) small

end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.cyclic_of_global
#print axioms OMA.S_oeis_a247838.of_global
