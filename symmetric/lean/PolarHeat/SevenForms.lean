/-
No further symmetric quotients of the simply connected metric occur.
-/
import PolarHeat.SevenAdjoint
import PolarHeat.SevenHeat
import PolarHeat.MarkedClassification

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

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    {p : X → Y}

include g m in
theorem forms (u : Symmetric T Y) (c : LocalCover p) :
    (Isometry p ∨ Subrotation.Projective b p) ∧ Module.finrank ℝ T = 133 ∧
      Irreducible Y ∧ Fails T Y := by
  obtain ⟨R,h⟩ := m.point_neg
  obtain ⟨d⟩ := (chart g m).central_action m.symmetric R
  obtain ⟨D,k,-⟩ := (chart g m).classify_cover m.symmetric R d u c
  obtain ⟨q,-⟩ := k.flat
  refine ⟨?_,heat g u q⟩
  obtain ⟨_,_,_,hc,_⟩ := q.presentation u
  have e := (scaled_diagram g).central (restricted g) hc.central
  rcases (scaled_diagram g).forms certified7 (Table.residues .seven) e with rfl|rfl
  · left
    apply Isometry.of_dist_eq
    intro x y
    obtain ⟨z,hz,he⟩ := (k.length x y).1
    change dist x (d.move z y) = _ at he
    rw [(d.stabilizes (k.upper hz) y).mpr hz] at he
    exact he.symm
  exact .inr ((sign_fibers g m d h c).mpr k.fibers)

end
end PolarHeat.Seven
