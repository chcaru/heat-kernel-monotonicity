/-
An inner-product preserving map into a possibly larger tangent space is linear.
-/
import PolarHeat.EuclideanCommutation

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

open Metric Set Riemann
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : M.Orbit X} {f : W → X} {u v : W} {r t : ℝ} {d : q.Normal}

namespace Plane
variable (p : Plane d f r)
include p

variable [FiniteDimensional ℝ T]

omit p [FiniteDimensional ℝ T] in
theorem linear_map (A : W → T) (h : ∀ a b, ⟪A a,A b⟫ = ⟪a,b⟫) :
    ∃ L : W →ₗᵢ[ℝ] T, ∀ a, L a = A a := by
  have ha (x y : W) : A (x+y) = A x + A y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,h]
    ring
  have hb (c : ℝ) (x : W) : A (c • x) = c • A x := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,inner_smul_right,h]
    ring
  let L : W →ₗ[ℝ] T := {toFun := A, map_add' := ha, map_smul' := hb}
  refine ⟨⟨L,fun x => ?_⟩,fun _ => rfl⟩
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simpa only [real_inner_self_eq_norm_sq] using! h x x)

end Plane
end Orbit
end SymmetricPair
end
end PolarHeat
