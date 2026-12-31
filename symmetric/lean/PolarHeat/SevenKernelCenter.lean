/-
The group kernel of the projective covering is exactly the full center.
-/
import PolarHeat.SevenDoubleCover
import PolarHeat.SevenCenter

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

omit [FiniteDimensional ℝ V] [MetricSpace X] [ChartedSpace (alg a) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,alg a) x)] in
lemma center_iff (g : Diagram 1 a) (r : Realizes (alg a) K) (x : X) :
    letI := b.group
    x ∈ Subgroup.center X ↔ Subrotation.read b x = 1 ∨ Subrotation.read b x = -1 := by
  letI := b.group
  change x ∈ Subgroup.center X ↔ (b x).val.val = 1 ∨ (b x).val.val = -1
  rw [← center g r,Subgroup.mem_center_iff,Subgroup.mem_center_iff]
  let e : X ≃* K := b.mulEquiv
  change (∀ y, y*x = x*y) ↔ ∀ z, z*e x = e x*z
  constructor
  · intro h z
    obtain ⟨y,rfl⟩ := e.surjective z
    rw [← map_mul,← map_mul,h]
  intro h y
  exact e.injective (by rw [map_mul,map_mul,h])

omit [FiniteDimensional ℝ V] in
theorem kernel_center (g : Diagram 1 a) (_m : Subrotation.Model r b) [Group Y] (c : Subrotation.Projective b p) :
    letI := b.group
    ∀ F : X →* Y, (F : X → Y) = p → F.ker = Subgroup.center X := by
  letI := b.group
  intro F hf
  ext x
  have ho : Subrotation.read b 1 = 1 := by
    change (b.mulEquiv 1).val.val = _
    rw [map_one]
    rfl
  rw [center_iff g r,MonoidHom.mem_ker,← F.map_one,show F x = p x from congrFun hf _,
    show F 1 = p 1 from congrFun hf _,c.2,ho]

end
end PolarHeat.Seven
