/-
The midpoint reflection carries the central sign from the identity to every point.
-/
import PolarHeat.SevenWeightClasses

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

include d in
lemma sign_action (h : ∀ x y z, Subrotation.read b z = -Subrotation.read b y →
    Subrotation.read b (R.s x z) = -Subrotation.read b (R.s x y))
    {z : V} (hz : z ∈ maximal E7 (axes a)) (hn : z ∉ lattice (axes a)) (x : X) :
    Subrotation.read b (d.move z x) = -Subrotation.read b x := by
  haveI := m.compact
  let y := ((chart g m).expo ∘ (chart g m).J.axis) 0
  have hg := (maximal E7 (axes a)).neg_mem hz
  have hw := (scaled_diagram g).coweights certified7 (restricted g)
  obtain ⟨γ,hγ,hy,hx⟩ := R.joined y x
  have e : R.s (γ (1/2)) y = x := by
    rw [← hy,← hx]
    exact R.metric.midpoint hγ
  have t := h (γ (1/2)) y _ (sign_pole g m d hg (by simpa using hn))
  rwa [d.reverses _ (hw.symm ▸ hg),neg_neg,e] at t

end
end PolarHeat.Seven
