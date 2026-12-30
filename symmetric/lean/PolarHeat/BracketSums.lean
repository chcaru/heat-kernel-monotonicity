/-
Finite sums in associative commutators.
-/
import PolarHeat.CommutatorCalculus

namespace PolarHeat.Bracket

variable {R ι : Type} [Ring R] (s : Finset ι) (f : ι → R) (a : R)

theorem sum_left : ⁅∑ i ∈ s, f i,a⁆ = ∑ i ∈ s, ⁅f i,a⁆ := by
  simp only [Ring.lie_def,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem sum_right : ⁅a,∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a,f i⁆ := by
  simp only [Ring.lie_def,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

end PolarHeat.Bracket
