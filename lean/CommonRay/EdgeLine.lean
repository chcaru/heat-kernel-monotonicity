/-
The straight variation of the endpoint is exactly a translated
one-parameter subgroup. Its tangent is independent of the point
on the edge.
-/
import CommonRay.Matrix
import CommonRay.Directions

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open Radial
variable {d : ℕ} {y t : ℝ}

def axis (d : ℕ) (y : ℝ) := generator (Radial.lift d y)

def tangentEdge (d : ℕ) := generator (Radial.lift d 1 - Radial.lift d 0)

theorem axis_tangent (d : ℕ) (y : ℝ) : Tangent (axis d y) :=
  ⟨skew _,traceless.mpr (Radial.trace_zero _ _)⟩

theorem edge_tangent (d : ℕ) : Tangent (tangentEdge d) := by
  refine ⟨skew _,traceless.mpr ?_⟩
  simp only [Pi.sub_apply,sum_sub_distrib,Radial.trace_zero,sub_zero]

def endpoint (d : ℕ) (y : ℝ) := ray _ (axis_tangent d y).path 1

theorem endpoint_val (d : ℕ) (y : ℝ) :
    (endpoint d y).val = point (Radial.lift d y) := by
  change NormedSpace.exp ((1:ℝ) • axis d y) = _
  rw [one_smul,axis,exponential]

theorem endpoint_cont (d : ℕ) : Continuous (endpoint d) := by
  have he : (fun y => (endpoint d y).val) = point ∘ Radial.lift d :=
    funext (endpoint_val d)
  have hh : Continuous fun y => (endpoint d y).val :=
    he.symm ▸ point_cont.comp (lift_smooth d).continuous
  exact hh.subtype_mk _

theorem minimal_edge (d : ℕ) (hy : y ∈ Set.Ioo (0:ℝ) 1) : minimal (Radial.lift d y) := by
  simpa only [one_smul] using minimal_path d hy.1.le hy.2.le zero_le_one (le_refl (1:ℝ))

theorem endpoint_ne (d : ℕ) (hy : y ∈ Set.Ioo (0:ℝ) 1) : endpoint d y ≠ 1 := by
  intro hh
  have he : point (Radial.lift d y) = 1 := (endpoint_val d y).symm.trans (congrArg Subtype.val hh)
  have hl := least_log (minimal_edge d hy) (0:Mat (d+2)) (by simp) (by simp)
    (by rw [he,NormedSpace.exp_zero])
  rw [show cost (0:Mat (d+2)) = 0 by simp [cost]] at hl
  exact (lift_cost d hy.2).not_ge hl

theorem lift_line (d : ℕ) (y s : ℝ) :
    Radial.lift d y + s • (Radial.lift d 1 - Radial.lift d 0) = Radial.lift d (y+s) := by
  funext i
  cases i using Fin.cases
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Radial.lift,Fin.cons_zero,
      Radial.center]
    ring
  next i =>
    cases i using Fin.cases <;>
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Radial.lift,Fin.cons_zero,
        Fin.cons_succ,Radial.center] <;> ring

theorem endpoint_line (d : ℕ) (y s : ℝ) :
    endpoint d y * ray _ (edge_tangent d).path s = endpoint d (y+s) := by
  apply Subtype.ext
  change (endpoint d y).val * NormedSpace.exp (s • tangentEdge d) = _
  rw [endpoint_val,endpoint_val,tangentEdge,← generator_smul,exponential,← point_add,lift_line]

end
end HeatKernel.FirstFoot.CommonRay
