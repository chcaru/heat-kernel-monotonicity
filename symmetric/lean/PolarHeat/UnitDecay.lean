/-
Uniform Gaussian decay of the iterated covariant derivative on ordered metric-unit inputs.
-/
import PolarHeat.CompactFrameBound
import PolarHeat.HorizontalDecay

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 130000

open Stencil
variable {U : Set E} {Y : Type} {D : Y → E → ℝ} {K : ℝ → Y → E → ℝ}

theorem unit_decay (k : Fast U D K) (ho : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hp : ∀ x ∈ U, Positive (g x)) (n : ℕ)
    {P : Set E} (hc : IsCompact P) (hs : P ⊆ U)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, ∀ x ∈ P, ∀ v : Fin n → E,
      (∀ j, g x (v j) (v j) = 1) →
      |covariant g (K t y) n (x,v)| ≤ Real.exp ((δ-D y x)/(4*t)) := by
  obtain ⟨R,hR⟩ := unit_ball hc (hg.continuousOn.mono hs) (fun x hx => hp x (hs hx))
  have ha := hc.prod (isCompact_closedBall (0 : Fin n → E) R)
  have hh := (fast_covariant k ho hg hp n).base _ ha (fun _ h => hs h.1) δ hd
  filter_upwards [hh] with t ht y x hx v hv
  exact (Real.norm_eq_abs _).symm.le.trans (ht y _ ⟨hx,hR _ hx n v hv⟩)

end Tensor
end
end PolarHeat.Geometry
