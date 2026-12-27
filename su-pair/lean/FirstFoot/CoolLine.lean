/-
The affine solution with equally spaced sites and prescribed center.
-/
import FirstFoot.CoolSmall

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

def slope (n : ℕ) (S : ℝ) (i : ℤ) := (2*i+1+2*S)/n
def line (n : ℕ) (S t : ℝ) (i : ℤ) := slope n S i * t

variable {n : ℕ} (hn : 0 < n) (S : ℝ) {t : ℝ}

include hn in
theorem line_row (ht : 0 < t) : OrderedLift n t (line n S t) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro i j hij
    have he : (i:ℝ) < j := by exact_mod_cast hij
    unfold line slope
    apply mul_lt_mul_of_pos_right _ ht
    apply div_lt_div_of_pos_right _ hp
    linarith only [he]
  intro i
  unfold line slope
  push_cast
  field_simp
  ring

include hn in
theorem line_law (ht : 0 < t) : ForceLaw (line n S t) (fun _ => 0) := by
  have h := Jets.force_sum ((line_row hn S ht).summable_odds ht)
  intro i
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addLeft (2*i))
  have he : HasSum (fun j => force (line n S t j-line n S t i))
      (-Jets.pull (line n S t) i) := by
    refine (e.hasSum_iff.mpr (h i)).neg.congr_fun fun j => ?_
    symm
    change -force (line n S t (2*i + -j) - line n S t i) = _
    rw [← force_neg]
    congr 1
    unfold line slope
    push_cast
    ring
  have hh := (h i).unique he
  rw [show (0:ℝ) = Jets.pull (line n S t) i by linarith only [hh]]
  exact h i

def uniform (hn : 0 < n) (S : ℝ) : Trajectory n where
  X := line n S
  v _ := slope n S
  F _ _ := 0
  row _ ht := line_row hn S ht
  law _ ht := line_law hn S ht
  cont _ := (continuous_const.mul continuous_id).continuousOn
  zero _ := mul_zero _
  velocity i t _ := ((hasDerivAt_id' t).const_mul (slope n S i)).congr_deriv (mul_one _)
  accel _ _ _ := hasDerivAt_const _ _

include hn in
theorem slope_sum : ∑ i ∈ range n, slope n S i = (n:ℝ)+2*S := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hs : ∑ i ∈ range n, (i:ℝ) = n*((n:ℝ)-1)/2 := by
    clear hn hp
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      rw [ih]
      ring
  unfold slope
  simp only [Int.cast_natCast,← sum_div,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,hs]
  field_simp
  ring

end Cooling

end
end HeatKernel.FirstFoot
