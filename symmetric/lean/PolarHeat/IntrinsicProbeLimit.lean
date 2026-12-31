/-
The limit varies jointly with the center on the full manifold.
-/
import PolarHeat.GaussianReading

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

open Geometry

include ev

theorem Evolution.probe_limit (hl : Positive l) (ht : 0 < t) {x : X}
    {J : Type*} {q : Filter J} {u : J → X} {ε : J → ℝ}
    (hu : Tendsto u q (𝓝 x)) (he : Tendsto ε q (𝓝[>] 0)) :
    Tendsto (fun j => A t (probe (halfDim E) (ε j) (u j))) q (𝓝 (reading E (A t) x)) := by
  obtain ⟨G,F,Z,r,d,h⟩ := moving (E:=E) x
  obtain ⟨χ,S,b⟩ := h.patch
  obtain ⟨n,hn⟩ := exists_nat_gt (halfDim E)
  have hx := mem_chart_source E x
  have hc := (chartAt E x).map_source hx
  have hv := ((chartAt E x).continuousAt hx).tendsto.comp hu
  have h₁ := local_value ev b hl hn ht b.center hc
  rw [(chartAt E x).left_inv hx] at h₁
  rw [h₁]
  apply (local_test ev b hl hn ht b.center hc hv he).congr'
  filter_upwards [hv.eventually (b.domain.mem_nhds b.center),
    hu.eventually ((chartAt E x).open_source.mem_nhds hx)] with j hj hk
  rw [b.base _ hj]
  simp only [Function.comp_apply,(chartAt E x).left_inv hk]

end
end PolarHeat.Riemann.Diffusion
