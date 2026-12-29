/-
Discharge both uniform heat estimates at minimizing midpoints.
-/
import PolarHeat.GlobalLower

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X]

namespace Bridge

variable {σ : ℝ → ℝ} {c : ℝ → X}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma Lower.half (h : Lower K σ)
    (hs : ∀ t : ℝ, 0 < t → σ (t/2) ≤ σ t) (hp : ∀ t, 0 < t → ∀ a b, 0 < K t a b) :
    ∃ A > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a x,
      A ≤ σ t * exp (dist a x ^ 2 / (2*t)) * K (t/2) a x := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [self_mem_nhdsWithin,half_time.eventually h] with t ht h a x
  have h' := h a x
  rw [scale,energy,show dist a x ^ 2 / 2 / (2*(t/2)) = dist a x ^ 2 / (2*t) by ring] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs _ ht)
    (exp_pos _).le) (hp _ (half_pos ht) _ _).le)

theorem local_bounds (p : LaplaceData μ K) (D : RadialMetric R T)
    (g : GaussianInput T K) (hl : Lower K (diagWeight K T.pole)) (a x : X) :
    LocalBounds μ K (diagWeight K T.pole) a x := by
  obtain ⟨U,hU,hu⟩ := ball_lower p g
  obtain ⟨A,hA,ha⟩ := hl.half (fun t ht => weight_half p T.S M.joining t ht _) p.kernel.pos
  refine ⟨?_,A,3,U,hA,by norm_num,hU,fun b hb =>
    ⟨Eventually.of_forall (midpoint_upper p D hb),hu.mono fun _ ht => ht _,?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact weight_size p T.S M.joining ht _
  filter_upwards [tendsto_fst.eventually ha] with z hz
  exact ⟨hz _ _,hz _ _⟩

end Bridge
end
end PolarHeat
