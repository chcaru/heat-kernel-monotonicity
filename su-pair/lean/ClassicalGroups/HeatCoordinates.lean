/-
Exponential-coordinate jets over the original matrix kernel and its Laplacian.
-/
import ClassicalGroups.SymmetricJet

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open MatrixHeat Geometric

def space (hn : 0 < n) (t : ℝ) (g : SU n) (X : Mat n) :=
  (field hn t (g.val * NormedSpace.exp X)).re

theorem space_smooth (hn : 0 < n) (ht : 0 < t) (g : SU n) :
    ContDiff ℝ 2 (space hn t g) := by
  have he : ContDiff ℝ 2 (NormedSpace.exp : Mat n → Mat n) :=
    MetricHeat.exp_smooth.of_le MetricHeat.two_le_smooth
  exact Complex.reCLM.contDiff.comp ((extend hn ht).smooth.comp (contDiff_const.mul he))

theorem space_zero (hn : 0 < n) (ht : 0 < t) (g : SU n) :
    space hn t g 0 = density t g := by simp [space,field_value hn ht]

theorem space_ray (hn : 0 < n) (ht : 0 < t) (g : SU n) {X : Mat n} (hx : Tangent X) (r : ℝ) :
    space hn t g (r • X) = density t (g * ray X hx.path r) :=
  (congrArg Complex.re (field_value hn ht (g * ray X hx.path r))).trans (Complex.ofReal_re _)

theorem space_line (hn : 0 < n) (ht : 0 < t) (g : SU n) {X : Mat n} (hx : Tangent X) :
    iteratedDeriv 2 (fun r : ℝ => (density t (g * ray X hx.path r) : ℂ)) 0 =
      (second (space hn t g) 0 X X : ℂ) := by
  have hf := space_smooth hn ht g
  have he : deriv (fun r => (density t (g * ray X hx.path r) : ℂ)) =
      fun s => (fderiv ℝ (space hn t g) (s • X) X : ℂ) := by
    funext s
    simp_rw [← space_ray hn ht g hx]
    simpa only [zero_add] using (d_line (hf.differentiable (by norm_num)) 0 X s).ofReal_comp.deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,he]
  simpa only [zero_add,zero_smul] using (d_field hf 0 X X 0).ofReal_comp.deriv

theorem time_trace (hn : 0 < n) (ht : 0 < t) (g : SU n) {ι : Type} [Fintype ι]
    {B : ι → Mat n} (h : Frame B) :
    deriv (fun r => density r g) t = ∑ i, second (space hn t g) 0 (B i) (B i) := by
  rw [((equation hn h).heat t ht g).deriv,rate,Frame.operator,Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [space_line hn ht g (h.tangent i),Complex.ofReal_re]
end
end HeatKernel.FirstFoot.Transitions
