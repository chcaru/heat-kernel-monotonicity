/-
The simultaneous quotient at radius ratio square root of three has triangular flat periods.
-/
import PolarHeat.UnequalPair
import PolarHeat.FlatAssembly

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

lemma reverse_second (x y : Two ℝ) :
    Submodule.span ℤ {x+y,x-y} = Submodule.span ℤ {x+y,y-x} := by
  have e (a b : Two ℝ) : a-b ∈ Submodule.span ℤ {x+y,b-a} := by
    rw [← neg_sub b a]
    exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
  exact Submodule.span_eq_span
    (Set.pair_subset (Submodule.subset_span (Set.mem_insert ..)) (e x y))
    (Set.pair_subset (Submodule.subset_span (Set.mem_insert ..)) (e y x))

lemma triangle_axes (x y : Two ℝ) (hx : ‖x‖ ^ 2 = π^2) (hy : ‖y‖ ^ 2 = 3*π^2)
    (ho : ⟪x,y⟫ = 0) : Block (Submodule.span ℤ {x+y,x-y}) := by
  rw [reverse_second]
  have he := inner_eq_zero_symm.mp ho
  refine .triangular (2*π^2) _ _ (by positivity) ?_ ?_ ?_
  · rw [norm_add_sq_real,hx,hy,ho]; ring
  · rw [norm_sub_sq_real,hx,hy,he]; ring
  rw [inner_add_left,inner_sub_right,inner_sub_right,ho,he,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,hx,hy]
  ring

theorem triangular : FlatList (periods u 1 (√3)) := by
  rw [periods,Deck.diagonal,(axes u zero_lt_one (by positivity : 0 < √3)).1,
    (axes u zero_lt_one (by positivity : 0 < √3)).2]
  apply Block.list
  apply triangle_axes
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [sq_abs]
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [sq_abs,mul_pow]
  simp [WithLp.prod_inner_apply]

end RoundRoot
end
end PolarHeat.Round
