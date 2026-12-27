/-
A finite positive expansion for a four-variable Schur polynomial.
Use strictly decreasing exponents before subtracting the staircase.
-/
import CommonRay.Modes

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

set_option maxHeartbeats 600000

def det3 (a b c d e f g h i : ℂ) : ℂ :=
  a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

def two (A B : ℕ) (x y : ℂ) : ℂ := x^A*y^B - y^A*x^B

def three (A B C : ℕ) (x y z : ℂ) : ℂ :=
  det3 (x^A) (y^A) (z^A) (x^B) (y^B) (z^B) (x^C) (y^C) (z^C)

def four (A B C : ℕ) (x y z w : ℂ) : ℂ :=
  x^A * three B C 0 y z w - y^A * three B C 0 x z w
  + z^A * three B C 0 x y w - w^A * three B C 0 x y z

def delta4 (x y z w : ℂ) := (x-y)*(x-z)*(y-z)*(x-w)*(y-w)*(z-w)

lemma slice {A B : ℕ} (h : B ≤ A) (x y : ℂ) :
    (∑ i ∈ range (A-B), y^(A-B-1-i) * x^(B+i)) * (x-y) = x^A - y^(A-B)*x^B := by
  have he : (∑ i ∈ range (A-B), y^(A-B-1-i) * x^(B+i)) =
      x^B * ∑ i ∈ range (A-B), x^i * y^(A-B-1-i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_add]; ring
  rw [he,mul_assoc,geom_sum₂_mul,mul_sub,← pow_add,Nat.add_sub_of_le h,mul_comm (x^B)]

def row (A B C : ℕ) (i j : ℕ) := C + (A-B-1-i) + (B-C-1-j)
def col (A B C : ℕ) (i j k : ℕ) := (A-B-1-i) + (B-C-1-j) + (C-1-k)

def basis2 {R : Type} [AddCommMonoid R] (A B : ℕ) (f : ℕ → ℕ → R) : R :=
  ∑ i ∈ range (A-B), f (B+i) (B + (A-B-1-i))
def basis3 {R : Type} [AddCommMonoid R] (A B C : ℕ) (f : ℕ → ℕ → ℕ → R) : R :=
  ∑ i ∈ range (A-B), ∑ j ∈ range (B-C),
    basis2 (B+i) (C+j) fun x y => f x y (row A B C i j)
def basis4 {R : Type} [AddCommMonoid R] (A B C : ℕ) (f : ℕ → ℕ → ℕ → ℕ → R) : R :=
  ∑ i ∈ range (A-B), ∑ j ∈ range (B-C), ∑ k ∈ range C,
    basis3 (B+i) (C+j) k fun x y z => f x y z (col A B C i j k)

def schur (A B C : ℕ) (x y z w : ℂ) :=
  basis4 A B C fun i j k l => x^i * y^j * z^k * w^l

lemma pair {A B : ℕ} (h : B ≤ A) (x y : ℂ) :
    (basis2 A B fun i j => x^i * y^j) * (x-y) = two A B x y := by
  have he : (basis2 A B fun i j => x^i * y^j) =
      y^B * ∑ i ∈ range (A-B), y^(A-B-1-i) * x^(B+i) := by
    rw [basis2,mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_add y]; ring
  rw [he,mul_assoc,slice h,mul_sub,← mul_assoc,← pow_add,Nat.add_sub_of_le h,two,mul_comm (x^A)]

def strip (A B : ℕ) (x z : ℂ) := ∑ i ∈ range (A-B), z^(A-B-1-i) * x^(B+i)

lemma double (A B C : ℕ) (x y z : ℂ) :
    (∑ i ∈ range (A-B), ∑ j ∈ range (B-C), z^(row A B C i j)*two (B+i) (C+j) x y) =
    z^C*(strip A B x z*strip B C y z - strip A B y z*strip B C x z) := by
  simp only [strip, sum_mul, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [two, row, pow_add]
  ring

lemma triple {A B C : ℕ} (h₁ : B < A) (h₂ : C < B) (x y z : ℂ) :
    (basis3 A B C fun i j k => x^i * y^j * z^k) * ((x-y)*(x-z)*(y-z)) =
      three A B C x y z := by
  have ht : (basis3 A B C fun i j k => x^i * y^j * z^k) * (x-y) =
      ∑ i ∈ range (A-B), ∑ j ∈ range (B-C), z^(row A B C i j)*two (B+i) (C+j) x y := by
    unfold basis3
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [← pair (show C+j ≤ B+i by have := mem_range.mp hj; omega), ← mul_assoc]
    congr 1
    rw [basis2,basis2,mul_sum]
    exact sum_congr rfl fun l _ => mul_comm _ _
  rw [← mul_assoc,← mul_assoc,ht,double]
  have hp : z^A = z^(A-B)*z^B := by rw [← pow_add, Nat.sub_add_cancel h₁.le]
  have hq : z^B = z^(B-C)*z^C := by rw [← pow_add, Nat.sub_add_cancel h₂.le]
  calc
    _ = z^C*((strip A B x z*(x-z))*(strip B C y z*(y-z)) -
        (strip A B y z*(y-z))*(strip B C x z*(x-z))) := by ring
    _ = _ := by
      unfold strip
      rw [slice h₁.le,slice h₂.le,slice h₁.le,slice h₂.le,three,det3,hp,hq]
      ring

def minor (A B C : ℕ) (x y z w : ℂ) :=
  det3 (strip A B x w) (strip A B y w) (strip A B z w)
    (strip B C x w) (strip B C y w) (strip B C z w)
    (strip C 0 x w) (strip C 0 y w) (strip C 0 z w)

lemma minor_sum (A B C : ℕ) (x y z w : ℂ) :
    (∑ i ∈ range (A-B), ∑ j ∈ range (B-C), ∑ k ∈ range C,
      w^(col A B C i j k) * three (B+i) (C+j) k x y z) = minor A B C x y z w := by
  simp only [minor, det3, strip, Nat.sub_zero, Nat.zero_add, sum_mul]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  simp only [col,three,det3,pow_add]
  ring

lemma reduce_minor {A B C : ℕ} (h : B < A) (l : C < B) (x y z w : ℂ) :
    minor A B C x y z w * (x-w) * (y-w) * (z-w) = four A B C x y z w := by
  have hp : w^A = w^(A-B)*w^B := by rw [← pow_add,Nat.sub_add_cancel h.le]
  have hq : w^B = w^(B-C)*w^C := by rw [← pow_add,Nat.sub_add_cancel l.le]
  calc
    _ = det3 (strip A B x w*(x-w)) (strip A B y w*(y-w)) (strip A B z w*(z-w))
      (strip B C x w*(x-w)) (strip B C y w*(y-w)) (strip B C z w*(z-w))
      (strip C 0 x w*(x-w)) (strip C 0 y w*(y-w)) (strip C 0 z w*(z-w)) := by
        rw [minor,det3,det3]
        ring
    _ = _ := by
      unfold strip
      rw [slice h.le,slice h.le,slice h.le,slice l.le,slice l.le,slice l.le,
        slice (Nat.zero_le C),slice (Nat.zero_le C),slice (Nat.zero_le C)]
      simp only [Nat.sub_zero, pow_zero, four, three, det3, hp, hq]
      ring

lemma identity {A B C : ℕ} (h₁ : B < A) (h₂ : C < B) (x y z w : ℂ) :
    four A B C x y z w = schur A B C x y z w * delta4 x y z w := by
  have ht : schur A B C x y z w * ((x-y)*(x-z)*(y-z)) = minor A B C x y z w := by
    rw [← minor_sum, schur, basis4,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have h : C+j < B+i := by have := mem_range.mp hj; omega
    have l : k < C+j := by have := mem_range.mp hk; omega
    rw [← triple h l,← mul_assoc (w^col A B C i j k)]
    congr 1
    simp only [basis3,basis2,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => mul_comm _ _
  rw [delta4,← mul_assoc,← mul_assoc,← mul_assoc,ht,reduce_minor h₁ h₂]

lemma four_ordinary (A B C : ℕ) (x y z w : ℂ) :
    (Matrix.of fun i j : Fin 4 => (![x,y,z,w] j:ℂ) ^ (![A,B,C,0] i:ℕ)).det =
      four A B C x y z w := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, four, three, det3]
  ring

end
end HeatKernel.FirstFoot.Witness
