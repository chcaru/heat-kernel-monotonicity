/-
Both nonisometric compact group forms of E7, with the intrinsic heat conclusion for each.
-/
import PolarHeat.SevenKernelCenter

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

set_option maxHeartbeats 800000 in
theorem both (g : Diagram 1 a) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (alg a) X)
      (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,alg a) x))
      (Y : Type) (_ : MetricSpace Y) (T : Type) (_ : NormedAddCommGroup T)
      (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T) (_ : ChartedSpace T Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y))
      (_ : Group X) (_ : Group Y) (p : X →* Y),
      Symmetric (alg a) X ∧ Symmetric T Y ∧
      LieGroup 𝓘(ℝ,alg a) ∞ X ∧ LieGroup 𝓘(ℝ,T) ∞ Y ∧
      (∀ x : X, Isometry (fun y => x * y)) ∧ (∀ x : X, Isometry (fun y => y * x)) ∧
      (∀ x : Y, Isometry (fun y => x * y)) ∧ (∀ x : Y, Isometry (fun y => y * x)) ∧
      SimplyConnectedSpace X ∧ ¬ SimplyConnectedSpace Y ∧ ¬ Nonempty (X ≃ᵢ Y) ∧
      LocalCover p ∧ p.ker = Subgroup.center X ∧ (∀ y, Nat.card {x // p x = y} = 2) ∧
      Nonempty (Riemann.Restricted (alg a) X (frequencies a) (lattice (axes a))) ∧
      Nonempty (Riemann.Restricted T Y (frequencies a) (maximal E7 (axes a))) ∧
      (Module.finrank ℝ (alg a) = 133 ∧ Irreducible X ∧ Fails (alg a) X) ∧
      (Module.finrank ℝ T = 133 ∧ Irreducible Y ∧ Fails T Y) := by
  obtain ⟨K,r,X,_,_,_,b,m,hx,q⟩ := group g
  obtain ⟨Y,_,T,_,_,_,_,_,p,u,hp,⟨w⟩⟩ := adjoint g m
  obtain ⟨ht,hn,he⟩ := adjoint_size g m u hp
  letI := b.group
  obtain ⟨lg,l,k⟩ := m.lie
  obtain ⟨gy,F,hF,ly,hy,ry⟩ := hp.1.quotient_group m.symmetric u hp.compatible l k
  have hc := kernel_center g m hp F hF
  subst p
  exact ⟨X,_,_,_,Y,_,T,_,_,_,_,_,_,gy,F,m.symmetric,u,lg,ly,l,k,hy,ry,hx,hn,he,hp.1,hc,ht,
    q,⟨w⟩,heat g m.symmetric (chart g m),heat g u w⟩

end
end PolarHeat.Seven
