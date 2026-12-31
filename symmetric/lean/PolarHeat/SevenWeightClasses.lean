/-
All coweights outside the period lattice act as the central sign at the identity.
-/
import PolarHeat.SevenGroup
import PolarHeat.ProjectiveSubrotation
import PolarHeat.ProjectiveRotations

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

omit [FiniteDimensional ℝ V] in
lemma weight_class (hx : x ∈ maximal E7 a) (hn : x ∉ lattice a) : x-base a ∈ lattice a := by
  obtain ⟨k,hk,ht,h⟩ := reduced checked7 (Table.residues .seven) hx
  change k < 2 at ht
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · simp [hn] at h
  simpa [base] using h

include d in
lemma sign_pole {z : V} (hz : z ∈ maximal E7 (axes a)) (hn : z ∉ lattice (axes a)) :
    Subrotation.read b (d.move z (((chart g m).expo ∘ (chart g m).J.axis) 0)) =
      -Subrotation.read b (((chart g m).expo ∘ (chart g m).J.axis) 0) := by
  have hw := (scaled_diagram g).coweights certified7 (restricted g)
  have he : base (axes a) ∈ coweights (frequencies a) := by
    rw [hw];exact weight_mem _ _ _
  have ht : NormedSpace.exp (flat g 0).val = 1 := by rw [map_zero];exact NormedSpace.exp_zero
  rw [(d.free _ (hw.symm ▸ hz) _ he _).mpr (weight_class hz hn),d.translates he,
    on_axis,on_axis,central_sign,ht]

end
end PolarHeat.Seven
