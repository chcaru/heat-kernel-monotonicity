/-
On a compact symmetric manifold metric splittability and smooth tensor splittability coincide.
-/
import PolarHeat.RiemannianSplitting

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem split_iff (s : Symmetric E X) : Riemann.Splits X ↔ SmoothSplit E X := by
  constructor
  · intro h
    obtain ⟨Y,l,P,hp⟩ := binary h
    choose Z d F a b c j u f g using fun i => factor s (isolate P i)
    let e := P.e.trans (Equiv.piCongrRight (fun i => (f i).toEquiv))
    have nt (i : Fin 2) : Nontrivial (Z i) := by
      letI := hp i
      exact (f i).symm.toEquiv.nontrivial
    refine ⟨Z,d,nt,F,a,b,c,j,fun i => (g i).manifold,u,fun i => (g i).distance,
      fun i => (g i).tensor,e,(criterion e s g).mpr ?_⟩
    intro x y
    rw [P.pythagoras]
    exact sum_congr rfl fun i _ => congrArg (·^2) ((f i).dist_eq _ _).symm
  rintro ⟨Y,m,nt,F,a,b,c,j,h,u,k,r,e,he⟩
  let P : MetricProduct X Y := ⟨e,(arbitrary (F:=F) e s).mp he⟩
  exact split_of_two P s.connected.toNonempty.some (by decide : (0:Fin 2) ≠ 1) (nt 0) (nt 1)

end ProductMetric

end
end PolarHeat.Riemann
