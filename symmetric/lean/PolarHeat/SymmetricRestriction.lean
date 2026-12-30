/-
Restriction and symmetry from a symmetry identity for a finite-rank kernel.
-/
import PolarHeat.ReproducingPair

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [MeasurableSpace X] {μ : Measure X}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {j : H →ₗ[ℝ] C(X,ℝ)}

open InnerProductSpace

def embed (j : H →ₗ[ℝ] C(X,ℝ)) : H →ₗ[ℝ] (X → ℝ) where
  toFun u := j u
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by simp only [map_smul,RingHom.id_apply]; rfl

namespace System
variable (p : System μ W j)
include p

/-- If application to either variable of the reproducing kernel gives
the same result, the operator takes its values in the original space
and is symmetric for that space's volume inner product. -/
theorem restrict (L : H →ₗ[ℝ] (X → ℝ))
    (hs : ∀ x y, L (value j x) y = L (value j y) x) :
    ∃ A : H →ₗ[ℝ] H, A.IsSymmetric ∧ ∀ u x, j (A u) x = L u x := by
  have hi : Function.Injective (embed j) := fun _ _ he =>
    p.injective (ContinuousMap.ext (congrFun he))
  obtain ⟨B,hB⟩ := (embed j).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let A := B.comp L
  have hv (y : X) (u : H) : ⟪A (value j y),u⟫ = L u y := by
    let d := (toDual ℝ H).symm (LinearMap.toContinuousLinearMap
      ((LinearMap.proj y).comp L))
    have hd (v : H) : ⟪d,v⟫ = L v y := toDual_symm_apply
    have hl : L (value j y) = embed j d := by
      funext x
      change L _ _ = j d x
      rw [hs,← hd,real_inner_comm,value_apply]
    change ⟪B (L (value j y)),u⟫ = _
    rw [hl,← LinearMap.comp_apply,hB]
    exact hd _
  have ha (u : H) : L u = embed j (LinearMap.adjoint A u) := by
    funext x
    change _ = j _ x
    rw [← value_apply,LinearMap.adjoint_inner_right,hv]
  have he (u : H) : A u = LinearMap.adjoint A u := by
    change B (L u) = _
    rw [ha,← LinearMap.comp_apply,hB]
    rfl
  refine ⟨A,?_,fun u x => ?_⟩
  · intro u v
    rw [← LinearMap.adjoint_inner_right,← he]
  · rw [he]
    exact congrFun (ha u).symm x

end System

end
end PolarHeat.Riemann.Modes
