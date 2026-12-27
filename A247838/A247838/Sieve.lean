import A247838.Cubic
namespace OMA.S_oeis_a247838
open Finset

def rootFloor (q b : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k+1, lo =>
      let z := lo + 2^k
      rootFloor q b k (if z^b < q then z else lo)

def gap (x n b bits : ℕ) : Bool :=
  let q := rf x n
  let r := rootFloor q b bits 1
  decide (r^b < q ∧ q < (r+1)^b)

lemma gap_sound {x n b bits : ℕ} (hx : 1 < x) (h : gap x n b bits = true) (y : ℕ) :
    repunit x n ≠ y^b := by
  intro he
  unfold gap at h
  simp only [rf_eq hx, he, decide_eq_true_eq] at h
  obtain ⟨h1,h2⟩ := h
  generalize rootFloor (y^b) b bits 1 = r at h1 h2
  rcases le_or_gt y r with h'|h'
  · exact (not_le_of_gt h1) (Nat.pow_le_pow_left h' _)
  · exact (not_le_of_gt h2) (Nat.pow_le_pow_left h' _)

def rq (x n : ℕ) := if x = 0 then 1 else if x = 1 then n else rf x n

lemma rq_eq (x : ℕ) {n : ℕ} (hn : 0 < n) : rq x n = repunit x n := by
  unfold rq
  split
  · subst x
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [repunit,sum_range_succ']
  split
  · subst x; simp [repunit]
  exact rf_eq (by omega) _

def allowed (m n b : ℕ) (s : List ℕ) : Prop :=
  ∀ i j : Fin m, rq i.val n % m = j.val^b % m → i.val ∈ s

lemma residue {p n q b m : ℕ} {s : List ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : allowed m n b s) (he : repunit p n = q^b) : p % m ∈ s := by
  apply h ⟨p%m,Nat.mod_lt _ hm⟩ ⟨q%m,Nat.mod_lt _ hm⟩
  dsimp only
  rw [rq_eq _ hn, ← Nat.pow_mod, ← he,repunit,repunit,sum_nat_mod,sum_nat_mod (range n) m
    (fun i ↦ p^i)]
  congr 1
  apply sum_congr rfl
  intro i _
  exact (Nat.pow_mod p i m).symm

lemma nonzero_mod {p m : ℕ} (hp : p.Prime) (h : 1 < m) (hm : m < p) :
    p % m ≠ 0 := by
  intro h0
  rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h0) with h'|h' <;> omega

def primes17 : List ℕ := [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]
def primes11 : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53]
def odds5 : List ℕ := [5,7,9,11,13,15,17,19,21]

theorem cube11cert : ∀ i : Fin 548, ∀ r ∈ ([97,125] : List ℕ),
    let x := 126*i.val+r
    x%13 ∈ ([5,8,12] : List ℕ) → gap x 11 3 57 = true := by decide +kernel

theorem cube13cert : ∀ i : Fin 477,
    let x := 6*i.val+5
    x%19 ∈ ([0,6,7,8,11,12,16,18] : List ℕ) → gap x 13 3 48 = true := by decide +kernel

theorem smallcert : ∀ i : Fin 18, gap (i.val+2) 11 3 57 = true ∧
    gap (i.val+2) 13 3 48 = true ∧ gap (i.val+2) 7 5 23 = true := by decide +kernel

theorem cube17cert : ∀ n ∈ primes17, ∀ i : Fin 157,
    (i.val+2)^(n-6) < 41^15 → gap (i.val+2) n 3 45 = true := by decide +kernel

theorem five7cert : ∀ i : Fin 331, ∀ r ∈ ([51,251,351] : List ℕ),
    let x := 550*i.val+r
    x%31 ∈ ([0,4,5,6,9,11,13,14,15,18,25,26,30] : List ℕ) → gap x 7 5 24 = true := by
  decide +kernel

theorem higher7cert : ∀ b ∈ ([11,13] : List ℕ), ∀ i : Fin 274,
    gap (2*b*(i.val+1)+1) 7 b 12 = true := by decide +kernel

theorem mids11cert : ∀ i : Fin 79, ∀ n ∈ primes11,
    (2*i.val+3)^(8*n-33) < 41^75 → ∀ b ∈ odds5, gap (2*i.val+3) n b 18 = true := by
  decide +kernel

end OMA.S_oeis_a247838
#print axioms OMA.S_oeis_a247838.mids11cert
