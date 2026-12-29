/-
Use a rotation at the specified root wall only. Ties of flat periods are not treated as conjugate points.
-/
import PolarHeat.SheetEstimates
import PolarHeat.Obstruction
import PolarHeat.RootProjection

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Bridge MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {k : ℝ → X → X → ℝ} {σ : ℝ → ℝ}
    [FiniteDimensional ℝ V] {Q : Submodule ℤ V} [DiscreteTopology Q]
    {M : LocalFlats X Q} {a : X} {f : V → X} {x v w : V}

open PDE Deck

variable {ι τ : Type} [Fintype ι] [Fintype τ] {R : ι → Factor V}
    {W : τ → V} {L H : Submodule ℤ V} {z ξ : V}


omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [FiniteDimensional ℝ V]
    [DiscreteTopology Q] in
theorem Cutting.many (h : Cutting L H z ξ) (hq : Q ≤ H) (hn : ξ ≠ 0)
    (hf : f ∈ M.charts a) (hm : M.CompleteChart f) (hr : Rotation f ξ a) :
    (midpoints a (f (cutPoint z ξ))).Infinite := by
  have hi : InCell Q (cutPoint z ξ) := cell_iff.mpr fun w hw =>
    cell_iff.mp h.minimizing w (h.sub (hq hw))
  refine LocalFlats.conjugate hf hm hi hr hn ?_
  rw [cutPoint,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,h.orth]
  ring

omit [FiniteDimensional ℝ V] [DiscreteTopology Q] in
theorem Cutting.principal (h : Cutting L H z ξ) (hq : Q ≤ H)
    (b : SheetEstimates M μ k σ a f) (hm : M.CompleteChart f)
    (hn : ξ ≠ 0) (hr : Rotation f ξ a) :
    Tendsto (fun t => scale σ (‖cutPoint z ξ‖ ^ 2 / 2) t *
      k t a (pathIn f (cutPoint z ξ) (z-ξ) 0 0)) (𝓝[>] 0) atTop := by
  have hp := h.many hq hn b.chart hm hr
  let c := pathIn f (cutPoint z ξ) (z-ξ) 0
  have hq' : energy a (c 0) = ‖cutPoint z ξ‖ ^ 2 / 2 :=
    (b.value _ _ _).trans (cost_zero (hq.trans h.sub) h.minimizing)
  have hx := (b.localBounds (c 0)).diverges (b.semigroup (cutPoint z ξ) (z-ξ) 0) (by simpa [c,pathIn] using hp)
  rw [hq'] at hx
  exact hx

theorem Cutting.wall (h : Cutting L H z ξ) (hq : Q ≤ H)
    (b : SheetEstimates M μ k σ a f) (hm : M.CompleteChart f)
    (hn : ξ ≠ 0) (hr : Rotation f ξ a)
    (hW : ∀ i, W i ∈ L) (i₀ : τ) (h₀ : W i₀ = 0)
    (hk : RegularKernel L (liftedKernel k a f W)) :
    (good L (liftedKernel k a f W)).Finite := by
  have he := h.domination hq hW i₀
    (S := scale σ (‖cutPoint z ξ‖ ^ 2 / 2))
    (K := fun i t => k t a (pathIn f (cutPoint z ξ) (z-ξ) (W i) 0))
    (J := fun i t => 2*t * velocity k (pathIn f (cutPoint z ξ) (z-ξ) (W i)) t a)
    (by rw [h₀];exact h.principal hq b hm hn hr)
    (fun t ht => mul_pos (b.weight _ ht) (exp_pos _)) (fun _ => b.sheet _ _ _)
  refine h.finite hk (a := fun t => 2*t / liftedKernel k a f W t (cutPoint z ξ)) (he.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← b.slope ht ((hk.smooth _ ht).differentiable one_ne_zero _),div_mul_eq_mul_div]
  simp [liftedKernel,pathIn]
end
end PolarHeat
