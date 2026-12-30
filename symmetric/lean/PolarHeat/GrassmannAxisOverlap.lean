/-
The overlap with the pole and the vanishing of all transverse coordinates.
-/
import PolarHeat.GrassmannGeodesic
import PolarHeat.OrientedFrameChange

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

lemma overlap (s : ℕ) (z : Fin 3 → ℝ) :
    (first s)ᵀ * point (axes s z) = diagonal (fun i => Real.cos (z i)) := by
  ext i j
  simp [Matrix.mul_apply,first,axes_point,top,bottom,diagonal_apply]
  split_ifs <;> simp_all

lemma axes_zero (z : Fin 3 → ℝ) :
    point (axes s z) * (point (axes s z))ᵀ = first s * (first s)ᵀ ↔
      ∀ i, Real.sin (z i) = 0 := by
  have ht := point_stiefel (axes s z)
  constructor
  · intro h i
    have he := congrArg (fun A : Frame s => A (bottom s i) i) (ht.change h.symm)
    simp [Matrix.mul_apply,first,axes_point,bottom,top] at he
    exact he.symm
  intro h
  let Q := point (axes s z)
  have he : first s * ((first s)ᵀ * Q) = Q := by
    ext (a|a) i <;> simp [Q,Matrix.mul_apply,first,axes_point,h,top,bottom]
  have hu : ((first s)ᵀ * Q) * ((first s)ᵀ * Q)ᵀ = 1 :=
    _root_.mul_eq_one_comm.mp (by rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,he];exact ht)
  change Q * Qᵀ = _
  conv_lhs => rw [← he]
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (first s),hu,Matrix.mul_one]

end ThreePlane
end
end PolarHeat
