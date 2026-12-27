import A247838.Height
namespace OMA.S_oeis_a247838
def rf (x n : ℕ) : ℕ := (x^n - 1) / (x-1)
lemma rf_eq {x : ℕ} (hx : 1 < x) (n : ℕ) : rf x n = repunit x n := by
  rw [rf, ← geom_sum_mul_of_one_le hx.le, Nat.mul_div_cancel _ (show 0 < x-1 by omega)]
  rfl
def belowTrial (q n : ℕ) : ℕ → ℕ → ℕ
| 0, lo => lo
| k+1, lo =>
    let z := lo + 2^k
    belowTrial q n k (if rf z n < q then z else lo)
def separated (x m n : ℕ) : Bool :=
  let q := rf x m
  let lo := belowTrial q n (if n = 3 then 32 else 18) 2
  decide (rf lo n < q ∧ q < rf (lo+1) n ∧ 1 < lo)
lemma separated_sound {x m y n : ℕ} (hx : 1 < x)
    (hs : separated x m n = true) : repunit x m ≠ repunit y n := by
  let k := belowTrial (rf x m) n (if n = 3 then 32 else 18) 2
  change decide (rf k n < rf x m ∧ rf x m < rf (k+1) n ∧ 1 < k) = true at hs
  obtain ⟨hl, hu, hk⟩ := of_decide_eq_true hs
  rw [rf_eq hk, rf_eq hx] at hl
  rw [rf_eq hx, rf_eq (show 1 < k+1 by omega)] at hu
  rcases le_or_gt y k with hy | hy
  · exact ne_of_gt ((repunit_mono hy le_rfl).trans_lt hl)
  · exact ne_of_lt (hu.trans_le (repunit_mono hy le_rfl))

def mids : List ℕ := [17,19,23,29,31,37,41,43,47,53]
def lengths : List ℕ := mids ++ [59,61,67,71,73,79,83,89,97,101,103,107,109,113]

theorem mids_mem {m : ℕ} (hp : m.Prime) (h1 : 17 ≤ m) (h2 : m < 59) :
    m ∈ mids := by
  have cert : ∀ i : Fin 59, i.val.Prime → 17 ≤ i.val → i.val ∈ mids := by decide +kernel
  exact cert ⟨m,h2⟩ hp h1

theorem lengths_mem {m : ℕ} (hp : m.Prime) (h1 : 17 ≤ m) (h2 : m < 119) :
    m ∈ lengths := by
  have cert : ∀ i : Fin 119, i.val.Prime → 17 ≤ i.val → i.val ∈ lengths := by decide +kernel
  exact cert ⟨m,h2⟩ hp h1

theorem certTwo : ∀ m ∈ lengths, ∀ n ∈ lengths, 23 ≤ m → n < m →
    separated 2 m n = true := by decide +kernel

set_option maxRecDepth 2048 in
theorem cert23lo : ∀ i : Fin 295, separated (2*i.val+3) 23 17 = true := by decide +kernel

set_option maxRecDepth 2048 in
theorem cert23hi : ∀ i : Fin 295, separated (2*i.val+3) 23 19 = true := by decide +kernel

theorem certOdd : ∀ i : Fin 15, ∀ m ∈ mids, ∀ n ∈ mids, 29 ≤ m → n < m →
    separated (2*i.val+3) m n = true := by decide +kernel

theorem cert11 : ∀ i : Fin 58, separated (i.val+2) 11 3 = true := by decide +kernel

#print axioms certTwo
#print axioms certOdd
#print axioms cert23lo
#print axioms cert23hi
#print axioms cert11
end OMA.S_oeis_a247838
