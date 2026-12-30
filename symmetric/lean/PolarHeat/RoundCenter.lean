/-
The radius factors in the metric and the derivatives of the tangent charts cancel.
-/
import PolarHeat.RoundMetricForm

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Bundle Manifold
open scoped Manifold
namespace Frames
variable (s : Frames E F)

open Geometry Riemann

lemma dvector (r : ℝ) (x : UnitVec E) (L : Two F →L[ℝ] F) (v : Two F) :
    fderiv ℝ (fun z => (s.parametrization r x (L z)).val) 0 v = r⁻¹ • s.up x (L v) := by
  let M : Two F →L[ℝ] F := r⁻¹ • L
  change fderiv ℝ (s.vector x ∘ M) 0 v = _
  rw [fderiv_comp _ ((s.smooth x).differentiable (by simp) _) M.differentiableAt,
    M.fderiv,ContinuousLinearMap.comp_apply,map_zero,s.vector_derivative]
  simp [M]

lemma central (hr : 0 < r) (x : UnitVec E) (L : Two F →L[ℝ] F) (v w : Two F) :
    metricPart r (fun z => (s.parametrization r x (L z)).val) 0 v w = ⟪L v,L w⟫ := by
  rw [metricPart_eq,s.dvector,s.dvector,real_inner_smul_left,real_inner_smul_right,
    (s.up x).inner_map_map]
  field_simp

lemma metric_center (hr : 0 < r) (hρ : 0 < ρ) (a : Pair E) : s.metric r ρ a 0 = innerSL ℝ := by
  let L := (ContinuousLinearMap.fst ℝ F F).comp (split F).toContinuousLinearMap
  let M := (ContinuousLinearMap.snd ℝ F F).comp (split F).toContinuousLinearMap
  ext v w
  rw [metric,add_apply,add_apply,innerSL_apply_apply,WithLp.prod_inner_apply]
  exact congrArg₂ (·+·) (s.central hr a.1 L v w) (s.central hρ a.2 M v w)
end Frames
end
end PolarHeat.Round
