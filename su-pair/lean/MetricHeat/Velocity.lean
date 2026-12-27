/-
Differentiate the coordinate maps along straight lines. Reflection in
the origin at the identity is the adjoint map in the ambient algebra,
so each reflected coordinate velocity is minus the adjoint velocity.
-/
import MetricHeat.Chart
import Mathlib.Analysis.Calculus.Deriv.Star

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {B : Fin d → Mat n}

theorem axis_derivative (x v : Params d) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

def Axes.column (h : Axes B) (g : SU n) (x : Params d) (i : Fin d) :=
  fderiv ℝ (fun y => (h.patch g y).val) x (direction i)

theorem Axes.column_derivative (h : Axes B) (g : SU n) (x : Params d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => (h.patch g (x + t • direction i)).val)
      (h.column g x i) 0 := by
  have hd := (h.patch_smooth g).differentiable (by simp)
  have h0 := axis_derivative x (direction i)
  simpa only [Function.comp_def,zero_smul,add_zero,Axes.column] using
    ((hd _).hasFDerivAt.comp_hasDerivAt 0 h0)

theorem Axes.column_center (h : Axes B) (g : SU n) (i : Fin d) :
    h.column g 0 i = g.val * B i := by
  have hv := (Turns.velocity (B i) (h.tangent i).path 0).const_mul g.val
  have hd := h.column_derivative g 0 i
  simp only [zero_add,h.patch_line] at hd
  have hz : (ray (B i) (h.tangent i).path 0).val = 1 := by
    simp only [ray,zero_smul,NormedSpace.exp_zero]
  rw [hz,one_mul] at hv
  exact hd.unique hv

theorem Axes.column_translate (h : Axes B) (g : SU n) (x : Params d) (i : Fin d) :
    h.column g x i = g.val * h.column 1 x i := by
  have hd := (h.column_derivative 1 x i).const_mul g.val
  simp only [h.patch_val,show (1 : SU n).val = 1 from rfl,one_mul] at hd
  exact (h.column_derivative g x i).unique hd

theorem Axes.patch_adjoint (h : Axes B) (x : Params d) :
    (h.patch 1 (-x)).val = star (h.patch 1 x).val := by
  simp only [h.patch_val,show (1 : SU n).val = 1 from rfl,one_mul,map_neg]
  rw [← (h.mix_tangent x).1,star_eq_conjTranspose,exp_conjTranspose,star_eq_conjTranspose]

theorem Axes.column_adjoint (h : Axes B) (x : Params d) (i : Fin d) :
    h.column 1 (-x) i = -star (h.column 1 x i) := by
  have hd := (h.column_derivative 1 x i).star
  have hv := (h.column_derivative 1 (-x) i).scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg
    (by simp)
  simp only [Function.comp_def,Pi.neg_apply,neg_smul,one_smul,← neg_add,h.patch_adjoint] at hv
  exact neg_eq_iff_eq_neg.mp (hv.unique hd)

theorem Axes.column_diff (h : Axes B) (g : SU n) (i : Fin d) :
    Differentiable ℝ (fun x => h.column g x i) := by
  have hd := (h.patch_smooth g).fderiv_right (m := ∞) (by simp)
  exact (hd.clm_apply contDiff_const).differentiable (by simp)

end
end HeatKernel.FirstFoot.MetricHeat
