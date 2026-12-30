/-
Identify the parameter derivative of the phase with a derivative of intrinsic squared distance.
-/
import PolarHeat.PolePhaseRate

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [IsManifold 𝓘(ℝ,E) ∞ X] {v : E}
open Pole
include b

variable {c : ℝ → X}
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem phase_derivative (h₀ : c 0 = x) (hc : ContinuousAt c 0)
    (hv : HasDerivAt (chartAt E x ∘ c) v 0) (hy : y ∈ ball x (d/2)) :
    HasDerivAt (fun s => dist y (c s)^2/2)
      (2 * phaseRate x Z d (chartAt E x x) v y) 0 := by
  let H : E → ℝ := fun p => heatPhase (Z (p,chartAt E x y))
  have hd : Differentiable ℝ H := (heatPhase_smooth.comp (b.moving.log.comp
    (contDiff_id.prodMk contDiff_const))).differentiable (by simp)
  have he := (((hd _).hasFDerivAt.comp_hasDerivAt 0 hv).const_mul 2)
  rw [Function.comp_apply,h₀] at he
  rw [phaseRate,Set.indicator_of_mem (ball_subset_closedBall hy)]
  refine he.congr_of_eventuallyEq ?_
  have hs : (chartAt E x ∘ c) 0 ∈ S := by simpa [h₀] using b.center
  have hx : c 0 ∈ (chartAt E x).source := h₀.symm ▸ mem_chart_source E x
  filter_upwards [hv.continuousAt.eventually (b.domain.mem_nhds hs),
    hc.eventually ((chartAt E x).open_source.mem_nhds hx)] with s hp hs'
  have hi := ball_subset_ball (half_lt_self b.moving.small).le hy
  obtain ⟨hz,hh,_⟩ := b.log _ hp y hi
  have hd' := (b.window _ hp).distance _ hz
  rw [hh,b.base _ hp,Function.comp_apply,(chartAt E x).left_inv hs'] at hd'
  simp only [Function.comp_apply,H,heatPhase,real_inner_self_eq_norm_sq,hd']
  ring
end Patch
end Moving
end
end PolarHeat.Riemann
