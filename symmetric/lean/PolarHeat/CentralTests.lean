/-
Large and small times from the same geometric tests for central quotients.
-/
import PolarHeat.MetricRise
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
    {W : τ → V} {L H : Submodule ℤ V} [DiscreteTopology L] {z ξ : V}
    {Y : Type*} [MetricSpace Y] [Nonempty Y] {P : LocalFlats Y L}
    {K : ℝ → Y → Y → ℝ}


/-- Euclidean conditions, all derived below in the absence of a fixed rise
with at most finitely many exceptional times of monotonicity. -/
structure CentralTests (R : ι → Factor V) (L Q : Submodule ℤ V) : Prop where
  length : ∀ H : Submodule ℤ V, Q ≤ H → ∀ z, Outside L H z →
    ∀ ξ, (2:ℝ) • ξ ∈ Q → ξ ≠ 0 → ⟪ξ,z⟫ = ‖ξ‖^2 → ‖z‖^2 ≤ 2*‖ξ‖^2
  mean : ∀ x s, Location L Q x s → ∀ v, PointTest L x v →
    ∑ c ∈ s, -⟪x-c,v⟫ * amp R (x-c) = 0

lemma Cutting.failure (h : Cutting L H z ξ) (hn : ξ ≠ 0) (hq : Q ≤ H)
    (hξ : (2 : ℝ) • ξ ∈ Q) (hm : QuotientHeat P K M μ k σ a f W) : Failure K := by
  obtain ⟨i,hi⟩ := hm.zero
  have hc := hm.estimates
  have he := h.ratio_limit hn hq hξ hm.periods i hi
    (S := scale σ (‖cutPoint z ξ‖ ^ 2 / 2)) (fun t ht => mul_pos (hc.weight _ ht) (exp_pos _))
    (K := fun i t => k t a (pathIn f (cutPoint z ξ) (z-ξ) (W i) 0))
    (J := fun i t => 2*t * velocity k (pathIn f (cutPoint z ξ) (z-ξ) (W i)) t a)
    (fun _ => hc.branch _ _ _)
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (liftedKernel k a f W t) (cutPoint z ξ) (z-ξ) ≠ 0 := by
    filter_upwards [he.eventually_ne (neg_ne_zero.mpr h.positive.ne'),self_mem_nhdsWithin] with t ht ht'
    intro e
    apply ht
    rw [← hc.sheets.slope ht' ((hm.regular.smooth _ ht').differentiable one_ne_zero _),
      e,mul_zero,zero_div]
  obtain ⟨h₁,h₂⟩ := h.point.consequence hm.regular hv
  exact Rejection.metric ⟨h₁,h₂⟩ hm.regular hm.profile

theorem QuotientHeat.tests (h : QuotientHeat P K M μ k σ a f W) (tr : Transversal L Q W)
    (s : SheetExpansion Q R σ (translated k a f)) (hn : ¬Failure K) : CentralTests R L Q := by
  constructor
  · intro H hQ z hz ξ hξ h0 he
    exact le_of_not_gt fun h' => hn ((show Cutting L H z ξ from
      ⟨hz,hQ hξ,he,h'⟩).failure h0 hQ hξ h)
  intro x b hl v hp
  by_contra he
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (liftedKernel k a f W t) x v ≠ 0 := by
    filter_upwards [(hl.normal tr s v).eventually_ne he] with t ht
    intro e
    apply ht
    change _ * fderiv ℝ (liftedKernel k a f W t) x v = 0
    rw [e,mul_zero]
  obtain ⟨h₁,h₂⟩ := hp.consequence h.regular hv
  exact hn (Rejection.metric ⟨h₁,h₂⟩ h.regular h.profile)
end
end PolarHeat
