/-
Quotienting a compact rotation subgroup by opposite matrices respects products.
-/
import PolarHeat.SubrotationReflections
import PolarHeat.BiInvariantQuotient

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
variable {K : Subgroup (SO ι)}

namespace Subrotation
variable {r : Realizes S K}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ K}

def Projective (a : X ≃ K) {Y : Type} [MetricSpace Y] (p : X → Y) : Prop :=
  LocalCover p ∧ ∀ x y, p y = p x ↔ read a y = read a x ∨ read a y = -read a x

omit [MetricSpace X] in
lemma read_injective (a : X ≃ K) : Function.Injective (read a) :=
  fun _ _ e => a.injective (Subtype.ext (Subtype.ext e))

omit [MetricSpace X] in
lemma read_product (a : X ≃ K) (x y : X) :
    letI := a.group
    read a (x*y) = read a x * read a y := by
  letI := a.group
  change (a.mulEquiv (x*y)).val.val = _
  rw [map_mul]
  rfl

lemma Projective.compatible {Y : Type} [MetricSpace Y] {p : X → Y} (h : Projective a p) :
    letI := a.group
    Compatible p := by
  letI := a.group
  intro x x' y y' hx hy
  rw [h.2] at hx hy ⊢
  rw [read_product,read_product]
  rcases hx with e|e <;> rcases hy with f|f <;> simp [e,f]

end Subrotation

end
end PolarHeat.RotationGroup
