/-
An actual compact matrix group with the simply connected E7 periods.
-/
import PolarHeat.SevenSimplyConnected

open Finset Real Filter Bundle Manifold
open scoped Manifold ContDiff
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

open Riemann Harmonic.Alcove
variable [FiniteDimensional ℝ V]
    {K : Subgroup (SO (Index a))} {r : Realizes (alg a) K}
    {X : Type} [MetricSpace X] [ChartedSpace (alg a) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,alg a) x)]
    {b : X ≃ K}

theorem group (g : Diagram 1 a) :
    ∃ (K : Subgroup (SO (Index a))) (r : Realizes (alg a) K)
      (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (alg a) X)
      (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,alg a) x)) (b : X ≃ K),
      Subrotation.Model r b ∧ SimplyConnectedSpace X ∧
        Nonempty (Riemann.Restricted (alg a) X (frequencies a) (lattice (axes a))) := by
  obtain ⟨K,hK⟩ := (constrained g).group
  obtain ⟨X,_,_,_,b,m⟩ := Subrotation.exists_model hK
  exact ⟨K,hK,X,_,_,_,b,m,simply g m,⟨chart g m⟩⟩

end
end PolarHeat.Seven
