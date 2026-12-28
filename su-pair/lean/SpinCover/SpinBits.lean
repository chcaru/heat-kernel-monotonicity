/-
Signs in the left and right regular representations of the real Euclidean Clifford algebra.
-/
import ClassicalGroups.Bott

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

abbrev Word (n : ℕ) := Fin n → Bool

def flip (i : Fin n) (s : Word n) : Word n := fun j => if j=i then !(s j) else s j

@[simp] theorem flip_self (i : Fin n) (s : Word n) : flip i (flip i s) = s := by
  funext j
  by_cases h : j=i <;> simp [flip,h]

theorem flip_comm (i j : Fin n) (s : Word n) :
    flip i (flip j s) = flip j (flip i s) := by
  funext k
  unfold flip
  split_ifs <;> rfl

def letter (s : Word n) (j : Fin n) : ℂ := if s j then -1 else 1

theorem letter_sq (s : Word n) (i : Fin n) : letter s i * letter s i = 1 := by
  unfold letter;split <;> simp

def sign (p : Finset (Fin n)) (s : Word n) := ∏ i ∈ p, letter s i

theorem sign_sq (p : Finset (Fin n)) (s : Word n) : sign p s * sign p s = 1 := by
  simp [sign,← prod_mul_distrib,letter_sq]

theorem sign_nonzero (p : Finset (Fin n)) (s : Word n) : sign p s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (sign_sq p s)

theorem sign_real (p : Finset (Fin n)) (s : Word n) : conj (sign p s) = sign p s := by
  simp [sign,letter,apply_ite]

theorem sign_flip (p : Finset (Fin n)) (s : Word n) (i : Fin n) :
    sign p (flip i s) = if i ∈ p then -sign p s else sign p s := by
  have he (j : Fin n) : letter (flip i s) j = (if j=i then -1 else 1)*letter s j := by
    by_cases h : j=i
    · subst j;cases hs : s i <;> simp [letter,flip,hs]
    simp [letter,flip,h]
  simp only [sign,he,prod_mul_distrib,prod_ite_eq']
  split <;> simp

theorem left_right (s : Word n) (i : Fin n) :
    sign (Iio i) s * sign (Ioi i) s * letter s i = sign univ s := by
  unfold sign
  rw [← prod_union,mul_comm,← prod_insert,show insert i (Iio i ∪ Ioi i) = univ from by
    ext k;simp;omega]
  · simp
  · exact disjoint_left.mpr fun j hj hj' => (mem_Iio.mp hj).not_ge (mem_Ioi.mp hj').le
end
end HeatKernel.Spin
