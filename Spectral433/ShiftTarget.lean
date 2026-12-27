import ShiftCost
import ShiftSplit
import ShiftFinite

/-!
A068869, Alexander R. Povolotsky's conjecture.
OEIS Foundation, https://oeis.org/A068869. The formal definition is expanded at the conclusion.
This module proves the reduction under the single explicit hypothesis SignedBound.
-/

namespace ShiftFactorial

open Brocard.FiberCalc

theorem no_shifted_square (cmp : SignedBound) (n : ℕ) (hn : 1 ≤ n) :
    ¬ IsSquare (n.factorial + n^2) := by
  rintro ⟨m,he⟩
  rw [← sq] at he
  rcases lt_or_ge n 49152 with hsmall | hlarge
  · exact ShiftSieve.finite_no_square hn hsmall he
  obtain ⟨U,V,hv,hu,hf⟩ := split (by omega) he
  exact exclude_tail cmp hlarge hv hu hf

theorem of_signed (cmp : SignedBound) :
    ∀ n : ℕ, 1 ≤ n → sInf {k : ℕ | IsSquare (n.factorial + k)} ≠ n^2 := by
  intro n hn h
  apply no_shifted_square cmp n hn
  rw [← h]
  refine Nat.sInf_mem (s := {k : ℕ | IsSquare (n.factorial + k)}) ?_
  let f := n.factorial
  have hle := Nat.le_mul_of_pos_left f (Nat.factorial_pos n)
  refine ⟨f*f-f,f,?_⟩
  exact Nat.add_sub_cancel' hle

end ShiftFactorial

#check @ShiftFactorial.of_signed
#print axioms ShiftFactorial.split
#print axioms ShiftSieve.finite_no_square
#print axioms ShiftFactorial.shifted_pair
#print axioms ShiftFactorial.exclude_tail
#print axioms ShiftFactorial.of_signed
