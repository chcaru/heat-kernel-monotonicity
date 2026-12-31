/-
The periods of this specific representation coincide with the coroot lattice.
-/
import PolarHeat.SevenCentralSign
import PolarHeat.ExceptionalForms
import PolarHeat.ExceptionalDual
import PolarHeat.IntrinsicCorootIff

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

def kernel (g : Diagram 1 a) := Subrotation.periods (flat g) (planes g).commute

def intrinsic (g : Diagram 1 a) (m : Subrotation.Model r b) :
    Riemann.Restricted (alg a) X (frequencies a) (kernel g) :=
  m.restricted (planes g) _ (Subrotation.periods_iff _)

theorem kernel_eq (g : Diagram 1 a) (m : Subrotation.Model r b) :
    kernel g = lattice (axes a) := by
  obtain ⟨_,_,_,h,_⟩ := (intrinsic g m).presentation m.symmetric
  have p := (scaled_diagram g).central (restricted g) h.central
  by_contra hn
  have e := (scaled_diagram g).generator certified7 (Table.residues .seven) p hn
  exact base_out g e

end
end PolarHeat.Seven
