/-
Supremum contraction and continuity of the heat action with moving initial data.
-/
import PolarHeat.ClassicalSemigroup

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

omit [MeasurableSpace X] in
lemma strip_uniform (h : ContinuousOn (Function.uncurry f) (Set.Icc s t ×ˢ Set.univ))
    (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ a ∈ Set.Icc s t, ∀ b ∈ Set.Icc s t,
      dist a b < δ → ∀ x, dist (f a x) (f b x) < ε := by
  obtain ⟨δ,hδ,hb⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous h) ε he
  exact ⟨δ,hδ,fun a ha b hb' hd x => hb (a,x) ⟨ha,Set.mem_univ _⟩
    (b,x) ⟨hb',Set.mem_univ _⟩ (by simpa [Prod.dist_eq] using hd)⟩

omit [MeasurableSpace X] in
lemma Solution.dist (h : Solution E u) (g : Solution E v)
    (hb : ∀ x, dist (u 0 x) (v 0 x) ≤ ε) (ht : 0 ≤ t) (x : X) :
    dist (u t x) (v t x) ≤ ε := by
  simp only [Real.dist_eq,abs_le] at hb ⊢
  have h₁ := (g.sub h).compare (constant ε) (fun y => by linarith [(hb y).1]) ht x
  exact ⟨by linarith,(h.sub g).compare (constant ε) (fun y => (hb y).2) ht x⟩

theorem backward_continuous (k : HeatKernel E μ K)
    (h : ContinuousOn (Function.uncurry u) (Set.Icc s t ×ˢ Set.univ)) (x : X) :
    ContinuousOn (fun r => action μ K (u r) (t-r) x) (Set.Icc s t) := by
  have hc (r) (hr : r ∈ Set.Icc s t) : Continuous (u r) :=
    h.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hr,Set.mem_univ y⟩)
  refine Metric.continuousOn_iff.mpr ?_
  intro a ha ε he
  have hp := half_pos he
  obtain ⟨δ,hδ,hd⟩ := strip_uniform h hp
  have G := k.solves (u a) (hc a ha)
  have hh : ContinuousOn (fun r => action μ K (u a) (t-r) x) (Set.Icc s t) :=
    G.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
      (fun _ hr => ⟨sub_nonneg.mpr hr.2,Set.mem_univ _⟩)
  obtain ⟨ρ,hρ,hr⟩ := Metric.continuousOn_iff.mp hh a ha _ hp
  refine ⟨min δ ρ,lt_min hδ hρ,fun b hb h₁ => ?_⟩
  have hb' := (k.solves (u b) (hc b hb)).dist G (ε := ε/2)
    (fun y => by simpa [action] using (hd b hb a ha (lt_min_iff.mp h₁).1 y).le)
    (sub_nonneg.mpr hb.2) x
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt hb' (hr b hb (lt_min_iff.mp h₁).2)).trans_eq (add_halves ε))
end
end PolarHeat.Riemann
