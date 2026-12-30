/-
Verify the full coordinate speed law for the antipodal product quotient.
-/
import PolarHeat.RoundCenter
import PolarHeat.RoundLocalSpeed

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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Projection r ρ p)

def speeds : letI := s.atlasFor h
    SpeedAtlas (Two F) X := by
  letI := s.atlasFor h
  refine {
    form := fun x => s.metric r ρ (rep h x)
    smooth := fun _ => (s.metric_smooth _ _ _).contDiffAt
    center := fun x => ?_
    symmetric := fun _ => Eventually.of_forall fun _ => s.metric_symm _ _ _ _
    speed := fun x => Eventually.of_forall fun u c v hc hd => ?_ }
  · rw [s.centered h,s.metric_center h.pos h.right]
  let a := rep h x
  let g := s.pair r ρ a
  let v₁ (z : Two F) := (g z).1.val
  let v₂ (z : Two F) := (g z).2.val
  have hg₁ := (s.pair_smooth r ρ a).1.differentiable (by simp) u
  have hg₂ := (s.pair_smooth r ρ a).2.differentiable (by simp) u
  have H := h.speed (c := g ∘ c)
    (hg₁.hasFDerivAt.comp_hasDerivAt_of_eq _ hd hc.symm)
    (hg₂.hasFDerivAt.comp_hasDerivAt_of_eq _ hd hc.symm)
  simp only [Function.comp_apply,hc,zero_add] at H
  rw [metric,add_apply,add_apply,metricPart_eq,metricPart_eq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  exact H
end Frames
end
end PolarHeat.Round
