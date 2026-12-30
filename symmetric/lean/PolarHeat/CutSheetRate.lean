/-
The normalized derivative at the designated wall for the full finite sum of sheets.
-/
import PolarHeat.DesignatedWall

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Bridge MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {k : ℝ → X → X → ℝ} {weight : ℝ → ℝ}
    [FiniteDimensional ℝ V] {Q : Submodule ℤ V} [DiscreteTopology Q]
    {M : LocalFlats X Q} {a : X} {f : V → X} {x v w : V}

open PDE Deck

variable {ι τ : Type} [Fintype ι] [Fintype τ] {R : ι → Factor V}
    {W : τ → V} {L H : Submodule ℤ V} {z ξ : V}

theorem Cutting.sheet_rate (h : Cutting L H z ξ) (hq : Q ≤ H)
    (b : SheetEstimates M μ k weight a f) (hm : M.CompleteChart f)
    (hn : ξ ≠ 0) (hr : Rotation f ξ a)
    (hW : ∀ i, W i ∈ L) (i₀ : τ) (h₀ : W i₀ = 0)
    (hk : RegularKernel L (liftedKernel k a f W)) :
    let G := liftedKernel k a f W
    Tendsto (fun t => (2*t / G t (cutPoint z ξ)) * fderiv ℝ (G t) (cutPoint z ξ) (z-ξ))
      (𝓝[>] (0:ℝ)) (𝓝 (-(ratio z ξ * ‖z-ξ‖^2))) := by
  have he := h.domination hq hW i₀
    (S := scale weight (‖cutPoint z ξ‖ ^ 2 / 2))
    (K := fun i t => k t a (pathIn f (cutPoint z ξ) (z-ξ) (W i) 0))
    (J := fun i t => 2*t * velocity k (pathIn f (cutPoint z ξ) (z-ξ) (W i)) t a)
    (by rw [h₀];exact h.principal hq b hm hn hr)
    (fun t ht => mul_pos (b.weight _ ht) (exp_pos _)) (fun _ => b.sheet _ _ _)
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← b.slope ht ((hk.smooth _ ht).differentiable one_ne_zero _),div_mul_eq_mul_div]
  simp [liftedKernel,pathIn]
end
end PolarHeat
