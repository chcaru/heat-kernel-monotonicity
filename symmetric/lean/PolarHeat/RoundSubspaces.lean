/-
The radial plane and the two transverse summands for a fixed pair of great-circle directions.
-/
import PolarHeat.SphereJacobi

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Frames PDE Deck
namespace RoundRoot

variable (u : UnitVec F)

def plane : Two ℝ →ₗᵢ[ℝ] Two F where
  toFun v := WithLp.toLp 2 (v.fst • u.val,v.snd • u.val)
  map_add' a b := by
    apply (split F).injective
    simp [split,add_smul]
  map_smul' c v := by
    apply (split F).injective
    simp [split,mul_smul]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul,u.property]

def left : (ℝ ∙ u.val)ᗮ →ₗᵢ[ℝ] Two F where
  toFun v := WithLp.toLp 2 (v.val,0)
  map_add' a b := by
    apply (split F).injective
    simp [split]
  map_smul' c v := by
    apply (split F).injective
    simp [split]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp

def right : (ℝ ∙ u.val)ᗮ →ₗᵢ[ℝ] Two F where
  toFun v := WithLp.toLp 2 (0,v.val)
  map_add' a b := by
    apply (split F).injective
    simp [split]
  map_smul' c v := by
    apply (split F).injective
    simp [split]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
end RoundRoot
end
end PolarHeat.Round
