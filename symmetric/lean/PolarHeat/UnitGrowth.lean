/-
The bound is uniform over all lists of unit tangent vectors for the chart metric.
-/
import PolarHeat.HorizontalGrowth
import PolarHeat.CompactFrameBound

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

theorem unit_growth (k : Growth U K) (ho : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hp : ∀ x ∈ U, Positive (g x)) (n : ℕ)
    {P : Set E} (hc : IsCompact P) (hs : P ⊆ U) :
    ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ y, ∀ x ∈ P, ∀ v : Fin n → E,
      (∀ j, g x (v j) (v j) = 1) → |covariant g (K t y) n (x,v)| ≤ C / t^m := by
  obtain ⟨R,hR⟩ := unit_ball hc (hg.continuousOn.mono hs) (fun x hx => hp x (hs hx))
  have ha := hc.prod (isCompact_closedBall (0 : Fin n → E) R)
  obtain ⟨m,C,hC,hk⟩ := (growth_covariant k ho hg hp n).polynomial 0 _ ha (fun _ h => hs h.1)
  refine ⟨m,C,hC,?_⟩
  intro t ht y x hx v hv
  rw [le_div_iff₀' (pow_pos ht.1 _)]
  simpa [Real.norm_eq_abs] using hk t ht y (x,v) ⟨hx,hR _ hx n v hv⟩

end Tensor
end
end PolarHeat.Geometry
