/-
The two orthogonal roots with multiplicity the dimension transverse to a great circle.
-/
import PolarHeat.RoundProjections
import PolarHeat.ManifoldList

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Frames PDE Deck
namespace RoundRoot

variable (u : UnitVec F)

variable [FiniteDimensional ℝ F] (w : Two F)

omit [FiniteDimensional ℝ F] in
lemma radial_norm : ‖(plane u).range.starProjection w‖^2 =
    ⟪u.val,w.fst⟫^2 + ⟪u.val,w.snd⟫^2 := by
  rw [proj_plane,LinearIsometry.norm_map,WithLp.prod_norm_sq_eq_of_L2]
  simp [sq_abs]

omit [FiniteDimensional ℝ F] in
lemma split_length (v : F) : ‖v‖^2 = ⟪u.val,v⟫^2 + ‖transverse u v‖^2 := by
  rw [Frames.transverse,norm_sub_sq_real,real_inner_smul_right,norm_smul,u.property,
    Real.norm_eq_abs,mul_one,sq_abs,real_inner_comm u.val v]
  ring

def roots (r ρ : ℝ) (i : Bool) : Factor (Two ℝ) where
  a := if i then WithLp.toLp 2 ((r*π)⁻¹,0) else WithLp.toLp 2 (0,(ρ*π)⁻¹)
  m := (finrank ℝ (ℝ ∙ u.val)ᗮ : ℝ)
  nonneg := Nat.cast_nonneg _

def jacobi (r ρ : ℝ) : JacobiFrame (roots u r ρ) where
  E := Two F
  axis := plane u
  root i := if i then (left u).range else (right u).range
  rank i := by
    cases i
    · exact congrArg Nat.cast (right u).equivRange.toLinearEquiv.finrank_eq.symm
    exact congrArg Nat.cast (left u).equivRange.toLinearEquiv.finrank_eq.symm
  resolve v := by
    change _ = ‖(plane u).range.starProjection v‖^2 + _
    rw [radial_norm,Fintype.sum_bool]
    simp only [Bool.false_eq_true,↓reduceIte,proj_left,proj_right,LinearIsometry.norm_map,
      WithLp.prod_norm_sq_eq_of_L2]
    change _ = _ + (‖transverse u v.fst‖^2 + ‖transverse u v.snd‖^2)
    linarith [split_length u v.fst,split_length u v.snd]
end RoundRoot
end
end PolarHeat.Round
