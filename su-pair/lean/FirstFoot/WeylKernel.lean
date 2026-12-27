/-
The Weyl spectral series, including confluent columns. Indexing by all
orderings of all representatives with 0 ≤ sum m < n divides by n!.
Singular weights have zero Vandermonde.
-/
import FirstFoot.WeylAlternating
import FirstFoot.WeylScale

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open Complex (I)

def casimir (m : Fin n → ℤ) : ℝ :=
  squares m - ((∑ i, m i:ℤ):ℝ)^2 / n - rhoSq n

def dimension (m : Fin n → ℤ) : ℂ := vandermonde m / (factorials n:ℂ)

def character (u : Vec n) (m : Fin n → ℤ) : ℂ :=
  (jets u m).det / ((2*I)^degree n * normal u)

def summand (t : ℝ) (u : Vec n) (m : Fin n → ℤ) : ℂ :=
  dimension m * character u m * (exp (-t * casimir m):ℂ)

def sector (t : ℝ) (u : Vec n) (h : ℤ) : ℂ :=
  ∑' m : Fiber n h, summand t u m.val

def kernel (t : ℝ) (u : Vec n) : ℂ :=
  (∑ h : Fin n, sector t u h.val) / (n.factorial:ℂ)

def multiplier (t : ℝ) (u : Vec n) : ℂ := (Weyl.constant n t:ℂ) * normal u

theorem multiplier_ne (t : ℝ) (u : Vec n) : multiplier t u ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (constant_pos n t).ne')
    (Complex.ofReal_ne_zero.mpr (normal_ne u))

theorem leading_eq (n : ℕ) : leading n * (2*I)^degree n = ((4*π:ℝ):ℂ)^degree n := by
  unfold leading
  rw [← mul_pow]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cancel_exp (t : ℝ) (m : Fin n → ℤ) :
    exp (-t * rhoSq n) * exp (-t * casimir m) =
      undo n t (∑ i, m i) * exp (-t * squares m) := by
  rw [undo,← exp_add,← exp_add,casimir]
  congr 1
  ring

theorem spectral_identity (T : ℝ) (u : Vec n) (m : Fin n → ℤ) :
    multiplier (π^2/T) u * summand (π^2/T) u m =
      (undo n (π^2/T) (∑ i, m i):ℂ) * orbit T u m := by
  have hf : (factorials n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factorials_pos n).ne'
  have hd : (normal u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normal_ne u)
  have hi : (2*I:ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have he := congrArg Complex.ofReal (cancel_exp (π^2/T) m)
  simp only [Complex.ofReal_mul] at he
  rw [summand,dimension,character,orbit_formula,Weyl.product,multiplier,Weyl.constant,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,← leading_eq]
  field_simp
  rw [mul_assoc] at *
  ring_nf at *
  grind

end
end HeatKernel.FirstFoot.Weyl
