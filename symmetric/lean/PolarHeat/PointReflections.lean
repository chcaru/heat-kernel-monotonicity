/-
A metric criterion for point symmetries upstairs, valid without compactness or a global injectivity-radius bound on a general target.
-/
import PolarHeat.UniformLocalCover
import PolarHeat.CentralFibers

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

/-- Continuous involutive isometries reversing all short segments about their centers.
The last field asserts that they reverse each minimizing segment about its midpoint. -/
structure PointReflections (S : A → A ≃ᵢ A) : Prop where
  fix : ∀ x, S x x = x
  twice : ∀ x, Involutive (S x)
  varies : ∀ y, Continuous (fun x => S x y)
  local_reverse : ∃ r > 0, ∀ x y, dist x y < r → dist y (S x y) = 2 * dist x y
  midpoint : ∀ {γ : ℝ → A}, Segment γ → S (γ (1/2)) (γ 0) = γ 1

namespace PointReflections
variable (h : PointReflections S)
include h

theorem transitive (j : PolarHeat.Joined A) (x y : A) :
    ∃ e ∈ transvections S, e x = y := by
  obtain ⟨γ,hγ,rfl,rfl⟩ := j x y
  refine ⟨_,Subgroup.subset_closure ⟨γ (1/2),γ 0,rfl⟩,?_⟩
  rw [IsometryEquiv.mul_apply,h.fix,h.midpoint hγ]

lemma center (x y : A) : dist x (S x y) = dist x y := by
  calc
    _ = dist (S x x) (S x y) := by rw [h.fix]
    _ = _ := (S x).dist_eq _ _

end PointReflections
end
end PolarHeat.Riemann
