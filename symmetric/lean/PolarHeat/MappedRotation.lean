/-
Reflection conjugacy and the endpoint action of a changed rotation.
-/
import PolarHeat.ManyPaths

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

lemma Mirror.map_normal {x y : V} :
    (Mirror.mk (A x) 0).linear (A y) = A ((Mirror.mk x 0).linear y) := by
  rw [Mirror.linear_eq,Mirror.linear_eq]
  simp [A.inner_map_map]

lemma Mirror.swap_normal {x y : V} :
    (Mirror.mk (-x) 0).linear y = (Mirror.mk x 0).linear y := by
  rw [Mirror.linear_eq,Mirror.linear_eq]
  simp [neg_div]

theorem Rotation.pre {f : W → X} {v : V} {a : X} (u : Rotation f (A v) a) :
    Rotation (f ∘ A) v a := by
  obtain ⟨g,h₁,h₂,h₃,h₄,h₅,h₆⟩ := u.orbit
  refine ⟨g,h₁,h₂,h₃,h₄,fun t x hx => h₅ t (A x) ?_,?_⟩
  · rwa [A.inner_map_map,A.norm_map]
  intro x
  rw [Function.comp_apply,Function.comp_apply,h₆,Mirror.map_normal]
end
end PolarHeat
