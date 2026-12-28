/-
Bound differentiation in any direction by the gradient energy.
-/
import SpinCover.SpinEnergy

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def Frame.coeffSq (a : Frame n) (X : Tangent n) := ∑ i, dot (a.V i) X ^ 2

theorem Frame.coeff_nonneg (a : Frame n) (X : Tangent n) : 0 ≤ a.coeffSq X :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem Frame.split (a : Frame n) (hf : f ∈ tower n m) (X : Tangent n) :
    field X f = ∑ i, dot (a.V i) X • field (a.V i) f := by
  obtain ⟨D,h⟩ := tower_first hf
  have hh := congrArg D (a.complete X)
  simp only [map_sum,map_smul] at hh
  simp only [(h _).1.eq]
  exact hh.symm

theorem Frame.directional (a : Frame n) (hf : f ∈ tower n m) (X : Tangent n) :
    energy (field X f) ≤ a.coeffSq X * a.gradient f := by
  let P (i : Fin a.d) (g : GroupEl n) := field (a.V i) f g ^ 2
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (P i) (haar n) :=
    integrable ((field (a.V i) f).continuous.pow 2)
  have hm : a.gradient f = ∫ g, ∑ i, P i g ∂haar n := by
    rw [integral_finsetSum _ hi]
    exact sum_congr rfl fun _ _ => energy_eq _
  rw [energy_eq,hm,← integral_const_mul]
  refine integral_mono (integrable ((field X f).continuous.pow 2))
    ((integrable_finsetSum _ hi).const_mul _) (fun g => ?_)
  rw [a.split hf X,ContinuousMap.sum_apply]
  simp only [ContinuousMap.smul_apply,smul_eq_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _
end
end HeatKernel.Spin
