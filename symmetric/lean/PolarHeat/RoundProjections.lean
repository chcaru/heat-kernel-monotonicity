/-
The three orthogonal projections in the product tangent space.
-/
import PolarHeat.RoundSubspaces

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

variable [FiniteDimensional ℝ F] (w : Two F)

omit [FiniteDimensional ℝ F] in
lemma proj_plane : (plane u).range.starProjection w =
    plane u (WithLp.toLp 2 (⟪u.val,w.fst⟫,⟪u.val,w.snd⟫)) := by
  refine eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _) ?_
  rw [mem_orthogonal']
  rintro _ ⟨z,rfl⟩
  rw [WithLp.prod_inner_apply]
  change ⟪transverse u w.fst,z.fst • u.val⟫ + ⟪transverse u w.snd,z.snd • u.val⟫ = 0
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm u.val,
    real_inner_comm u.val (transverse u w.snd),orth,orth]
  ring

def transversePart (v : F) : (ℝ ∙ u.val)ᗮ :=
  ⟨transverse u v,mem_orthogonal_singleton_iff_inner_right.mpr (orth u v)⟩

lemma proj_left : (left u).range.starProjection w = left u (transversePart u w.fst) := by
  refine eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _) ?_
  rw [mem_orthogonal']
  rintro _ ⟨z,rfl⟩
  rw [WithLp.prod_inner_apply]
  change ⟪w.fst - transverse u w.fst,z.val⟫ + ⟪w.snd - 0,(0:F)⟫ = 0
  rw [Frames.transverse,sub_sub_cancel,real_inner_smul_left,
    mem_orthogonal_singleton_iff_inner_right.mp z.property,inner_zero_right,mul_zero,add_zero]

lemma proj_right : (right u).range.starProjection w = right u (transversePart u w.snd) := by
  refine eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _) ?_
  rw [mem_orthogonal']
  rintro _ ⟨z,rfl⟩
  rw [WithLp.prod_inner_apply]
  change ⟪w.fst - 0,(0:F)⟫ + ⟪w.snd - transverse u w.snd,z.val⟫ = 0
  rw [Frames.transverse,sub_sub_cancel,real_inner_smul_left,
    mem_orthogonal_singleton_iff_inner_right.mp z.property,inner_zero_right,mul_zero,add_zero]
end RoundRoot
end
end PolarHeat.Round
