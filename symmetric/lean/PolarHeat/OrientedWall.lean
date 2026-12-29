/-
A rotation for each positive root suffices for either orientation of its wall.
-/
import PolarHeat.DesignatedWall
import PolarHeat.Separation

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
lemma Rotation.negative (h : Rotation f ξ a) (hf : f ∈ M.charts a)
    (hξ : (2:ℝ) • ξ ∈ Q) : Rotation f (-ξ) a := by
  obtain ⟨g,hc,hi,h₀,ha,hb,h₁⟩ := h.orbit
  refine ⟨g,hc,hi,h₀,ha,?_,?_⟩
  · intro t x hx
    rw [inner_neg_left,norm_neg] at hx
    have he := M.period _ _ hf x _ (Q.neg_mem hξ)
    rw [← he]
    apply hb
    rw [inner_sub_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linarith
  intro x
  rw [h₁,Mirror.linear_eq,Mirror.linear_eq,norm_neg,inner_neg_left]
  congr 2
  rw [mul_neg,neg_div,neg_smul,smul_neg,neg_neg]

omit [Fintype ι] in
theorem SheetEstimates.tight (p : Periods R L Q) (hz : Outside L H z) (hq : Q ≤ H)
    (h : SheetEstimates M μ k σ a f) (hm : M.CompleteChart f)
    (rot : ∀ i, Rotation f (axis R i) a)
    (hW : ∀ i, W i ∈ L) (h₀ : ∃ i,W i = 0)
    (hk : RegularKernel L (liftedKernel k a f W)) (hi : (good L (liftedKernel k a f W)).Infinite) :
    Tight R z := by
  intro i ht
  by_contra! he
  obtain ⟨u,hu⟩ := h₀
  refine hi ((p.cut hz hq ht he).wall hq h hm (p.nonzero ht) ?_ hW u hu hk)
  rcases ht.value (p.central hz hq) with he|he
  · rw [he];exact rot _
  rw [he]
  exact (rot _).negative h.chart (p.coroot _)
end
end PolarHeat
