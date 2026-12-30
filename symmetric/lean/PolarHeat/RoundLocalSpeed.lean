/-
Compute the speed at a simultaneous quotient point from either local lift.
-/
import PolarHeat.SphereArcSpeed
import PolarHeat.RoundTopology

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

namespace Projection
variable (h : Projection r p)
include h

lemma local_cost (a : Pair E) :
    ∀ᶠ b in 𝓝 a, dist (p a) (p b) ^ 2 = cost r a b := by
  have hh : cost r a a < cost r a (anti a) := by
    have hx : arc r a.1 (opposite a.1) = r * π := by simp [arc,opposite,a.1.property]
    have hp := h.pos
    simp only [cost,arc_self,anti,hx,zero_pow (by decide : 2 ≠ 0),zero_add]
    positivity
  have hc := (cost_right r a).comp anti_cont
  filter_upwards [(isOpen_lt (cost_right r a) hc).mem_nhds (x := a) hh]
    with b hb
  rw [h.formula,min_eq_left (le_of_lt (show cost r a b < cost r a (anti b) from hb))]

theorem speed {c : ℝ → Pair E} {v w : E} {z : ℝ}
    (h₁ : HasDerivAt (fun t => (c t).1.val) v z)
    (h₂ : HasDerivAt (fun t => (c t).2.val) w z) :
    Tendsto (fun t => dist (p (c z)) (p (c (z+t)))^2 / t^2) (𝓝[≠] 0)
      (𝓝 (r^2 * ‖v‖^2 + r^2 * ‖w‖^2)) := by
  have hc₁ : ContinuousAt (fun u => (c u).1) z :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h₁.continuousAt
  have hc₂ : ContinuousAt (fun u => (c u).2) z :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h₂.continuousAt
  have ht : Tendsto (fun t : ℝ => z+t) (𝓝[≠] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add
      (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have he := ((hc₁.prodMk hc₂).tendsto.comp ht).eventually (h.local_cost (c z))
  refine ((arc_speed (c := fun t => (c t).1) r h₁).add
    (arc_speed (c := fun t => (c t).2) r h₂)).congr' ?_
  filter_upwards [he] with t hu
  change dist (p (c z)) (p (c (z+t)))^2 = cost r (c z) (c (z+t)) at hu
  rw [hu,cost,add_div]
end Projection
end
end PolarHeat.Round
