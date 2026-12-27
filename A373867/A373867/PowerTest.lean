import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.NormNum

/-!
A finite, proof-producing test for non-powers.
The search procedures only generate witnesses; every final interval and every
divisibility claim is checked afresh. No primality test is needed per input.
-/

set_option autoImplicit false
namespace Leyland.Verify

def sift : List ℕ → Bool
  | [] => true
  | p::l => decide p.Prime && decide (¬ p ∣ l.prod) && sift l

lemma sift_sound (l : List ℕ) (h : sift l = true) : Squarefree l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [sift,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp : Irreducible p := h.1.1.prime.irreducible
    rw [List.prod_cons,squarefree_mul_iff]
    exact ⟨hp.isRelPrime_iff_not_dvd.mpr h.1.2,hp.squarefree,ih h.2⟩

def wheel : ℕ := 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030

lemma wheel_sq : Squarefree wheel := by
  let l : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]
  rw [show wheel = l.prod by decide +kernel]
  exact sift_sound _ (by decide +kernel)

lemma wheel_bound {b n r : ℕ} (hb : 1 < b) (hr : 2 ≤ r) (hn : n = b^r)
    (hg : Nat.gcd n wheel = 1) : r ≤ n.log2 / 9 := by
  have hc : ∀ i : Fin 512, 1 < i.val → Nat.gcd i.val wheel ≠ 1 := by decide +kernel
  have hmin : 2^9 ≤ b := by
    by_contra! h
    apply hc ⟨b,h⟩ hb
    apply Nat.eq_one_of_dvd_one
    rw [← hg]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans
      (show b ∣ n by rw [hn]; exact dvd_pow_self b (by omega))) (Nat.gcd_dvd_right _ _)
  have hp : 0 < n := by rw [hn]; exact pow_pos (by omega) _
  rw [Nat.le_div_iff_mul_le (by norm_num),Nat.le_log2 hp.ne',mul_comm,pow_mul,hn]
  exact Nat.pow_le_pow_left hmin _

lemma exact_order {q b e r : ℕ} (hq : 0 < q) (hf : Squarefree q) (hr : 0 < r)
    (hd : q^e ∣ b^r) (hn : ¬ q^(e+1) ∣ b^r) : r ∣ e := by
  let k := e/r
  have hle : k*r ≤ e := Nat.div_mul_le_self _ _
  by_cases he : k*r = e
  · exact ⟨k,by rw [mul_comm]; exact he.symm⟩
  have hd' : (q^k)^r ∣ b^r := by
    rw [← pow_mul]; exact (Nat.pow_dvd_pow _ hle).trans hd
  obtain ⟨a,ha⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hr.ne').mp hd'
  have h₁ : q^(k*r)*q ∣ q^(k*r)*a^r := by
    rw [← pow_succ]
    have := (Nat.pow_dvd_pow q (show k*r+1 ≤ e by omega)).trans hd
    rwa [ha,mul_pow,← pow_mul] at this
  have ht : q ∣ a := (hf.dvd_pow_iff_dvd hr.ne').mp
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq _) h₁)
  have h₂ : q^(k+1) ∣ b := by rw [ha,pow_succ]; exact Nat.mul_dvd_mul_left _ ht
  have h₃ : q^((k+1)*r) ∣ b^r := by rw [pow_mul]; exact pow_dvd_pow_of_dvd h₂ _
  have hu : e < k*r+r := Nat.lt_div_mul_add hr
  exact (hn ((Nat.pow_dvd_pow q (by rw [add_mul,one_mul]; omega)).trans h₃)).elim

def orderGuess (n : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | i+1,q =>
    if n%q = 0 then
      let e := 2 * orderGuess n i (q*q)
      if n%(q^(e+1)) = 0 then e+1 else e
    else 0

def binary (n k : ℕ) : ℕ → ℕ → ℕ
  | 0,z => z
  | i+1,z =>
    let t := z+2^i
    binary n k i (if t^k < n then t else z)

def newton (n k : ℕ) : ℕ → ℕ → ℕ
  | 0,z => z
  | i+1,z =>
    let t := ((k-1)*z+n/z^(k-1))/k
    if z ≤ t then z else newton n k i t

def bracket (n k : ℕ) : Bool :=
  let h := n.log2/k+1
  let z := if h ≤ 25 then binary n k h 0 else newton n k (k+16) (2^h)
  decide (z^k < n) && decide (n < (z+1)^k)

lemma bracket_sound {n k b : ℕ} (he : bracket n k = true) : n ≠ b^k := by
  unfold bracket at he
  dsimp only at he
  have h := Bool.and_eq_true_iff.mp he
  have h₁ := of_decide_eq_true h.1
  have h₂ := of_decide_eq_true h.2
  intro hn
  rw [hn] at h₁ h₂
  have claim (z : ℕ) (hlo : z^k < b^k) (hhi : b^k < (z+1)^k) : False := by
    rcases le_or_gt b z with h|h
    · exact hlo.not_ge (Nat.pow_le_pow_left h _)
    · exact hhi.not_ge (Nat.pow_le_pow_left h _)
  exact claim _ h₁ h₂

def sweep (n e : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | i+2 => (decide (e%(i+2) ≠ 0) || bracket n (i+2)) && sweep n e (i+1)

lemma sweep_sound {n e r b : ℕ} (hr : 2 ≤ r) (he : r ∣ e)
    {k : ℕ} (hk : r ≤ k) (h : sweep n e k = true) : n ≠ b^r := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [sweep] at h
      have hh := Bool.and_eq_true_iff.mp h
      rcases hk.eq_or_lt with hkr|hkr
      · subst r
        exact bracket_sound (by simpa [Nat.mod_eq_zero_of_dvd he] using hh.1)
      · exact ih (by omega) hh.2

def rejects (n : ℕ) : Bool :=
  let q := Nat.gcd n wheel
  if q = 1 then sweep n 0 (n.log2/9) else
    let e := orderGuess n 13 q
    decide (0 < e) && decide (q^e ∣ n) && decide (¬ q^(e+1) ∣ n) && sweep n e e

theorem rejects_sound {n b r : ℕ} (hn : 1 < n) (hr : 2 ≤ r) (h : rejects n = true) :
    n ≠ b^r := by
  intro hp
  have hb : 1 < b := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' r
    rw [one_pow,← hp] at this
    omega
  let q := Nat.gcd n wheel
  have hq : 0 < q := Nat.gcd_pos_of_pos_left _ (by omega : 0 < n)
  by_cases he : q = 1
  · rw [rejects,ite_eq_left he] at h
    exact sweep_sound hr (dvd_zero _) (wheel_bound hb hr hp he) h hp
  · let e := orderGuess n 13 q
    have hc : (0 < e ∧ q^e ∣ n) ∧ ¬q^(e+1) ∣ n ∧ sweep n e e = true := by
      simp only [rejects, show Nat.gcd n wheel ≠ 1 from he, ite_false, Bool.and_eq_true,
        decide_eq_true_eq] at h
      exact ⟨h.1.1,h.1.2,h.2⟩
    have hf : Squarefree q := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right _ _) wheel_sq
    have hd := exact_order hq hf (show 0 < r by omega)
      (show q^e ∣ b^r by rw [← hp]; exact hc.1.2)
      (show ¬ q^(e+1) ∣ b^r by rw [← hp]; exact hc.2.1)
    exact sweep_sound hr hd (Nat.le_of_dvd hc.1.1 hd) hc.2.2 hp

end Leyland.Verify
#print axioms Leyland.Verify.rejects_sound
