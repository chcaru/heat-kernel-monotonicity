/-
Each projective fiber has two elements, and the two Riemannian manifolds are nonisometric.
-/
import PolarHeat.SevenForms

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
theorem adjoint_size (u : Symmetric T Y) (c : Subrotation.Projective b p) :
    (∀ y : Y, Nat.card {x // p x = y} = 2) ∧ ¬ SimplyConnectedSpace Y ∧
      ¬ Nonempty (X ≃ᵢ Y) := by
  obtain ⟨R,h⟩ := m.point_neg
  obtain ⟨d⟩ := (chart g m).central_action m.symmetric R
  have lo := ((scaled_diagram g).maximal_form certified7).sub
  have hi := ((scaled_diagram g).coweights certified7 (restricted g)).symm.le
  have hf := (sign_fibers g m d h c.1).mp c
  have hd := (chart g m).marked m.symmetric R d u c.1 lo hi hf
  obtain ⟨q,-⟩ := hd.flat
  have hn : ¬SimplyConnectedSpace Y := by
    intro e
    have hk := ((q.simply_iff u).mp e).trans ((scaled_diagram g).lattice_eq (restricted g))
    apply not_period g m
    rw [← hk]
    exact weight_mem _ _ _
  refine ⟨?_,hn,fun ⟨e⟩ => hn (e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp
    (simply g m))⟩
  intro y
  obtain ⟨x,rfl⟩ := c.1.1 y
  obtain ⟨e,-⟩ := hd.size x
  rw [← Nat.card_congr e,(scaled_diagram g).degree certified7 (Table.residues .seven)]
  rfl

end
end PolarHeat.Seven
