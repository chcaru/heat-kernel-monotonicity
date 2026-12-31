/-
Simply connected group chart and evaluation of its exponential in matrix coordinates.
-/
import PolarHeat.SevenPeriodKernel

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

def chart (g : Diagram 1 a) (m : Subrotation.Model r b) :
    Riemann.Restricted (alg a) X (frequencies a) (lattice (axes a)) :=
  m.restricted (planes g) _ (fun x => by rw [← kernel_eq g m]; exact Iff.rfl)

theorem simply (g : Diagram 1 a) (m : Subrotation.Model r b) :
    SimplyConnectedSpace X :=
  ((chart g m).simply_iff m.symmetric).mpr ((scaled_diagram g).lattice_eq (restricted g)).symm

lemma on_axis (g : Diagram 1 a) (m : Subrotation.Model r b) (t : V) :
    Subrotation.read b (((chart g m).expo ∘ (chart g m).J.axis) t) =
      NormedSpace.exp (flat g t).val := by
  change (b (b.symm (Subrotation.expo r (flat g t)))).val.val = _
  rw [b.apply_symm_apply]
  rfl

end
end PolarHeat.Seven
