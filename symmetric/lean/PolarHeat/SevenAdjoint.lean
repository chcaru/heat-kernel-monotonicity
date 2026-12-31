/-
Existence of the compact projective quotient with maximal coweight periods.
-/
import PolarHeat.SevenSignFibers
import PolarHeat.ExceptionalCutSpan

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

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open Subrotation
variable (g : Diagram 1 a) (m : Subrotation.Model r b) {R : Reflections (alg a) X}
    (d : CentralAction (frequencies a) (lattice (axes a))
      ((chart g m).expo ∘ (chart g m).J.axis) R.s)

theorem adjoint (g : Diagram 1 a) (m : Subrotation.Model r b) :
    ∃ (Y : Type) (_ : MetricSpace Y) (T : Type) (_ : NormedAddCommGroup T)
      (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T) (_ : ChartedSpace T Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)) (p : X → Y),
      Symmetric T Y ∧ Subrotation.Projective b p ∧
      Nonempty (Riemann.Restricted T Y (frequencies a) (maximal E7 (axes a))) := by
  have lo := ((scaled_diagram g).maximal_form certified7).sub
  have hi := ((scaled_diagram g).coweights certified7 (restricted g)).symm.le
  haveI := discrete_full ((scaled_diagram g).full_span (restricted g)) hi
  obtain ⟨R,h⟩ := m.point_neg
  obtain ⟨d⟩ := (chart g m).central_action m.symmetric R
  obtain ⟨Y,w,T,n,j,f,l,v,p,u,c,hf,q,-⟩ := (chart g m).intermediate m.symmetric R d lo hi
  exact ⟨Y,w,T,n,j,f,l,v,p,u,(sign_fibers g m d h c).mpr hf,⟨q⟩⟩

end
end PolarHeat.Seven
