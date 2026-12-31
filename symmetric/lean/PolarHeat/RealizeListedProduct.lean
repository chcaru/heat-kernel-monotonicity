/-
Replace all metric factors by their smooth realizations and apply the tensor criterion.
-/
import PolarHeat.RealizeListedFactor

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem smooth (s : Symmetric E X) (h : Listed X) : SmoothListed E X := by
  obtain ⟨ι,l,Y,m,P,hp⟩ := FlatBlocks.refine_list h
  let x : X := s.connected.toNonempty.some
  letI : ∀ i, Nonempty (Y i) := fun i => ⟨P.e x i⟩
  choose Z d F i j k a b u hu using fun i => realize (hp i)
  let e : X ≃ ∀ i, Z i := P.e.trans (Equiv.piCongrRight (fun i => (u i).toEquiv))
  refine ⟨ι,l,Z,d,F,i,j,k,a,b,e,(criterion e s (fun i => (hu i).1)).mpr ?_,hu⟩
  intro y z
  rw [P.pythagoras]
  exact sum_congr rfl fun i _ => congrArg (·^2) ((u i).dist_eq (P.e y i) (P.e z i)).symm

end ProductMetric

end
end PolarHeat.Riemann
