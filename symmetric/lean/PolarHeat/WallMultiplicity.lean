/-
Moving wall minimizers give infinitely many distinct unit-interval restrictions and divergence at the sharp Gaussian scale.
-/
import PolarHeat.IntrinsicRootFlows
import PolarHeat.InfiniteMinimizers

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

open Real
variable (e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (q.expo 0))
    {σ : X → X ≃ᵢ X} {i : ι} {z : q.J.E} {g : ℝ → X ≃ᵢ X}

include s in
theorem Restricted.routes_on_wall {v : V} (hv : |⟪(Q i).a,v⟫| = 1)
    (hm : InCell Λ v) : (routes (q.expo 0) (q.expo (q.J.axis v))).Infinite := by
  obtain ⟨σ,_,e,_,u⟩ := q.flows s
  obtain ⟨z,hz,hu⟩ := q.unit_direction i
  obtain ⟨g,hg⟩ := u i z hz
  have hi := (hg.midpoints q s e hu v hv).2.2
  let m : Set.Icc (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
  intro h
  apply hi
  apply (h.image (fun f => f m)).subset
  rintro _ ⟨t,rfl⟩
  obtain ⟨ha,hb,_,hc⟩ := hg.minimizers q s e hu v hv hm t
  exact ⟨_,⟨_,hc,ha,hb,rfl⟩,rfl⟩

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}

include s in
theorem Restricted.wall_diverges (k : HeatKernel E μ K) {v : V}
    (hv : |⟪(Q i).a,v⟫| = 1) (hm : InCell Λ v) :
    Tendsto (fun t : ℝ => t^((Module.finrank ℝ E:ℝ)/2) *
      exp (‖v‖^2/(4*t)) * K t (q.expo 0) (q.expo (q.J.axis v))) (𝓝[>] 0) atTop := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  have hd := (q.between s v 0).mpr (by simpa)
  rw [map_zero,sub_zero] at hd
  rw [← hd]
  exact k.many_geodesics _ _ (q.routes_on_wall s hv hm)

end
end PolarHeat.Riemann
