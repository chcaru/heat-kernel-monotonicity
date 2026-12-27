/-
The chart metric on an arbitrary parameter velocity is the squared
Frobenius speed of its image. The coordinate matrix is positive
definite wherever the determinant is positive.
-/
import MetricHeat.Metric
import Mathlib.Analysis.Matrix.Order

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {B : Fin d → Mat n}

theorem dot_swap (X Y : Mat n) : dot X Y = dot Y X := by
  have h (A : Mat n) : (star A).trace.re = A.trace.re := by
    rw [star_eq_conjTranspose,trace_conjTranspose,Complex.star_def,Complex.conj_re]
  rw [dot,dot,← h,star_mul,star_star]

theorem dot_combine (X : Mat n) (r : Params d) (A : Fin d → Mat n) :
    dot X (∑ i, r i • A i) = ∑ i, r i * dot X (A i) := by
  simp only [dot,Finset.mul_sum,mul_smul_comm,trace_sum,trace_smul,Complex.re_sum,
    Complex.smul_re,smul_eq_mul]

theorem resolve (v : Params d) : (∑ i, v i • direction i) = v := by
  funext j
  simp [direction,Finset.sum_apply,Pi.single_apply]

theorem Axes.velocity_formula (h : Axes B) (g : SU n) (x v : Params d) :
    fderiv ℝ (fun y => (h.patch g y).val) x v = ∑ i, v i • h.column g x i := by
  let A := fderiv ℝ (fun y => (h.patch g y).val) x
  have he := congrArg A (resolve v)
  rw [map_sum] at he
  simpa only [map_smul,Axes.column] using he.symm

theorem Axes.velocity_norm (h : Axes B) (g : SU n) (x v : Params d) :
    v ⬝ᵥ (h.metric g x *ᵥ v) = speedSq (fderiv ℝ (fun y => (h.patch g y).val) x v) := by
  rw [h.velocity_formula,← dot_self,dot_combine]
  refine sum_congr rfl fun i _ => ?_
  rw [dot_swap,dot_combine]
  simp only [mulVec,dotProduct,Axes.metric,of_apply]
  exact congrArg (v i * ·) (sum_congr rfl fun j _ => mul_comm _ _)

theorem Axes.nonneg (h : Axes B) (g : SU n) (x : Params d) :
    (h.metric g x).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩
  · ext i j
    rw [conjTranspose_apply,star_trivial,Axes.metric,of_apply,of_apply,dot_swap]
  rw [star_trivial,h.velocity_norm]
  exact speedSq_nonneg _

theorem Axes.positive (h : Axes B) (g : SU n) (x : Params d)
    (hx : 0 < (h.metric g x).det) : (h.metric g x).PosDef :=
  (h.nonneg g x).posDef_iff_det_ne_zero.mpr hx.ne'

end
end HeatKernel.FirstFoot.MetricHeat
