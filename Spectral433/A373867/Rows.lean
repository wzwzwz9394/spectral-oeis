import A373867.PowerTest

set_option autoImplicit false
namespace Leyland.Verify

def upto (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => P (k+1) && upto P k

lemma upto_get {P : ℕ → Bool} {i k : ℕ} (h : upto P k = true)
    (hi : 0 < i) (hk : i ≤ k) : P i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [upto,Bool.and_eq_true] at h
    rcases hk.eq_or_lt with he|he
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

def cut (y : ℕ) : ℕ :=
  if y ≤ 160 then y else
  if y < 200 then 36 else
  if y < 240 then 19 else
  if y < 300 then 12 else
  if y < 380 then 7 else
  if y < 480 then 5 else
  if y < 635 then 3 else
  if y < 1040 then 2 else 1

def pair (x y : ℕ) : Bool :=
  if x ≤ 1 then true else
  if x = 2 ∧ (y = 4 ∨ y = 6) then true else
  if (x^y+y^x) > 2^271*(x*y)^38*(Nat.gcd (x^y) (y^x)) then true else
  rejects ((x^y+y^x))

def block (d y : ℕ) : Bool :=
  let v := y/d
  upto (fun u => if Nat.gcd u v = 1 then pair (u*d) y else true)
    (min (cut y) (v-1))

def row (y : ℕ) : Bool :=
  (decide (y ≤ 160) || decide (2^271*(y*y)^38 < (cut y+1)^y)) &&
  upto (fun k => if y%k = 0 then block k y && block (y/k) y else true) 33

def band (a len : ℕ) : Bool := upto (fun i => row (a+i)) len

end Leyland.Verify
