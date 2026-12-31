/-
The two notions of compact-type irreducibility agree on every compact connected symmetric manifold.
-/
import PolarHeat.SmoothIrreducible
import PolarHeat.IntrinsicClassification

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace CoverCriterion

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem irreducible (s : Symmetric E X) : Irreducible X ↔ CompactIrreducible E X := by
  constructor
  · intro h
    obtain ⟨V,_,_,_,ι,_,Q,L,⟨q⟩,_⟩ := (manifold_classification.2.1 s h).1
    have hc := (q.irreducible_iff s).mp h
    obtain ⟨Y,m,c,b,p,u,e,sc,⟨r⟩⟩ := q.universal s hc.full
    exact ⟨Y,m,u.compact,sc,r.nontrivial_of_root u hc.some,c,u.manifold,b,u.distance,u.tensor,
      p,e.metric.1,e.metric.2.1,e.tangent,mt (ProductMetric.split_iff u).mpr (r.nonsplit u hc)⟩
  rintro ⟨Y,m,a,b,t,c,g,l,d,z,p,ho,hp,hi,hn⟩
  letI := s.manifold
  letI := s.distance
  have u := symmetric s hi hp ho
  exact ⟨Y,m,a,b,t,p,(covering hi hp ho).metric,segments E,mt (ProductMetric.split_iff u).mp hn⟩

end CoverCriterion

end
end PolarHeat.Riemann
