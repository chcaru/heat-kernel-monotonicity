/-
The adjoint period quotient identifies exactly the opposite matrix pairs.
-/
import PolarHeat.SevenSignAction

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
lemma not_period : base (axes a) ∉ lattice (axes a) := by
  rw [← kernel_eq g m]
  exact base_out g

include d in
lemma sign_fibers (h : ∀ x y z, Subrotation.read b z = -Subrotation.read b y →
    Subrotation.read b (R.s x z) = -Subrotation.read b (R.s x y))
    (c : LocalCover p) : Subrotation.Projective b p ↔ d.Fibers (maximal E7 (axes a)) p := by
  have hw := (scaled_diagram g).coweights certified7 (restricted g)
  have e (x y : X) : (∃ z ∈ maximal E7 (axes a), d.move z x = y) ↔
      Subrotation.read b y = Subrotation.read b x ∨ Subrotation.read b y = -Subrotation.read b x := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      by_cases he : z ∈ lattice (axes a)
      · exact .inl (congrArg (Subrotation.read b) ((d.stabilizes (hw.symm ▸ hz) x).mpr he))
      exact .inr (sign_action g m d h hz he x)
    rintro (e|e)
    · exact ⟨0,Submodule.zero_mem _,(d.zero x).trans ((Subrotation.read_injective b e).symm)⟩
    have hh : base (axes a) ∈ maximal E7 (axes a) := weight_mem _ _ _
    exact ⟨_,hh,Subrotation.read_injective b ((sign_action g m d h hh (not_period g m) x).trans e.symm)⟩
  exact ⟨fun h x y => (h.2 x y).trans (e x y).symm,fun h => ⟨c,fun x y =>
    (h x y).trans (e x y)⟩⟩

end
end PolarHeat.Seven
