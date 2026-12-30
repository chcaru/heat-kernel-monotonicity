/-
A local metric projection preserves rays and the norms of every differential of the exponential.
-/
import PolarHeat.VariationSpeed
import PolarHeat.ManifoldList
import PolarHeat.UniformCover

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable {D : Submodule ℤ V}

open Metric
variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    (u : Symmetric T Y) {p : X → Y} (c : LocalCover p)
    (hs : ContMDiff 𝓘(ℝ,q.J.E) 𝓘(ℝ,T) ∞ (p ∘ q.expo))

include c in
omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ E] [ChartedSpace E X] [ChartedSpace T Y]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)] in
theorem LocalCover.project_ray {r : ℝ} {γ : ℝ → X} (hc : Continuous γ) (hg : Geodesic r γ) :
    Geodesic r (p ∘ γ) := by
  intro t
  obtain ⟨s,hr,he⟩ := hg t
  obtain ⟨d,hd,hh⟩ := c.2.2 (γ t)
  obtain ⟨δ,hδ,ha⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds t hr)
      (hc.continuousAt.preimage_mem_nhds (ball_mem_nhds (γ t) hd)))
  refine ⟨δ,hδ,fun b hb w hw => ?_⟩
  exact (hh _ (ha hb).2 _ (ha hw).2).trans (he _ (ha hb).1 _ (ha hw).1)

include s u c hs in
theorem Restricted.project_norm (v w : q.J.E) :
    ‖mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,T) (p ∘ q.expo) v w‖ =
      ‖mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) q.expo v w‖ := by
  haveI := s.manifold
  haveI := s.tensor
  haveI := s.distance
  haveI := u.manifold
  haveI := u.tensor
  haveI := u.distance
  have h₁ := variation_speed (a := v) hs w
  have h₂ := variation_speed (a := v) q.smooth w
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  obtain ⟨r,hr,h⟩ := c.2.2 (q.expo v)
  have hc : Continuous (fun t : ℝ => q.expo (v+t • w)) :=
    q.smooth.continuous.comp (by fun_prop)
  have he : ∀ᶠ t : ℝ in 𝓝 0, q.expo (v+t • w) ∈ ball (q.expo v) r :=
    (hc.continuousAt (x := (0:ℝ))).preimage_mem_nhds (isOpen_ball.mem_nhds
      (by simpa using hr : q.expo (v+(0:ℝ) • w) ∈ ball (q.expo v) r))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rw [Function.comp_apply,Function.comp_apply,h _ (mem_ball_self hr) _ ht]

end
end PolarHeat.Riemann
