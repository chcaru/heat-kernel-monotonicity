/-
Root axes have length radius times pi and form a basis for the flat.
-/
import PolarHeat.RoundJacobiFrame
import PolarHeat.DiagonalPair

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

lemma size : ‖(roots u r ρ true).a‖ ^ 2 = (r*π)⁻¹ ^ 2 ∧
    ‖(roots u r ρ false).a‖ ^ 2 = (ρ*π)⁻¹ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  simp [roots,mul_pow,inv_pow,sq_abs]

lemma axes (hr : 0 < r) (hρ : 0 < ρ) :
    Deck.axis (roots u r ρ) true = WithLp.toLp 2 (r*π,0) ∧
    Deck.axis (roots u r ρ) false = WithLp.toLp 2 (0,ρ*π) := by
  have hp := pi_pos
  unfold Deck.axis
  rw [(size (r := r) (ρ := ρ) u).1,(size (r := r) (ρ := ρ) u).2]
  constructor <;> apply (split ℝ).injective <;> simp [split,roots] <;> field_simp

lemma independent (hr : 0 < r) (hρ : 0 < ρ) :
    space ![Deck.axis (roots u r ρ) true,Deck.axis (roots u r ρ) false] = ⊤ := by
  rw [(axes u hr hρ).1,(axes u hr hρ).2]
  let q : Fin 2 → Two ℝ := ![WithLp.toLp 2 (r*π,0),WithLp.toLp 2 (0,ρ*π)]
  refine eq_top_iff.mpr ?_
  intro z _
  have he : (z.fst / (r*π)) • q 0 + (z.snd / (ρ*π)) • q 1 = z := by
    apply (split ℝ).injective
    have hn := mul_ne_zero hr.ne' pi_ne_zero
    have hm := mul_ne_zero hρ.ne' pi_ne_zero
    simp [split,q,hn,hm]
    rfl
  rw [← he]
  exact (space q).add_mem ((space q).smul_mem _ (space_mem _ _))
    ((space q).smul_mem _ (space_mem _ _))
end RoundRoot
end
end PolarHeat.Round
