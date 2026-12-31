/-
A homogeneous trajectory reversed by point symmetries is geodesic with its actual differential speed.
-/
import PolarHeat.DoublingSpeed
import PolarHeat.AmbientInvolution
import PolarHeat.MetricReflections

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ChordAtlas

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

lemma homogeneous {γ : ℝ → X} {d : ℝ} (hc : Continuous γ) (s : Symmetric E X)
    (he : ∀ a b, dist (γ a) (γ b) = dist (γ 0) (γ (b-a)))
    (h : ∀ t, ∃ e : X ≃ᵢ X, AtPoint E (γ t) e ∧ e (γ 0) = γ (2*t)) (hd : 0 ≤ d)
    (hs : Tendsto (fun t => dist (γ 0) (γ t)^2/t^2) (𝓝[≠] 0) (𝓝 (d^2))) :
    Geodesic d γ := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨r,hr,_,ho⟩ := Reflection.opposite_radius (E := E) (X := X)
  have hl : ∀ᶠ t in 𝓝 0, dist (γ 0) (γ (2*t)) = 2 * dist (γ 0) (γ t) := by
    filter_upwards [(hc.tendsto _).eventually (Metric.ball_mem_nhds (γ 0) hr)] with t ht
    obtain ⟨e,hx,hy⟩ := h t
    rw [← hy,ho _ _ _ hx ht,dist_comm]
  obtain ⟨δ,hδ,hg⟩ := Metric.mem_nhds_iff.mp
    (linear_distance (f := fun t => dist (γ 0) (γ t)) (fun _ => dist_nonneg) hd hs hl)
  intro t
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro a ha b hb
  have hm : b-a ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,← Real.dist_eq]
    exact (dist_triangle_right b a t).trans_lt (by
      rw [Metric.mem_ball] at ha hb
      linarith)
  rw [he,show dist (γ 0) (γ (b-a)) = |b-a| * d from hg hm,abs_sub_comm]

end ChordAtlas
end
end PolarHeat.Riemann
