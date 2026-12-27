/-
Reintroduce the center and bound single-site displacements.
-/
import FirstFoot.CoolUniform

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n : ℕ} {T S : ℝ} (A : Trajectory n)

/-- This normalization corresponds to a sum S of the terminal turns. -/
def Center (A : Trajectory n) (S : ℝ) := ∀ t, 0 < t →
  ∑ i ∈ range n, A.X t i = (n+2*S)*t

variable {A} (hc : Center A S)
include hc

theorem Center.total (ht : 0 < T) : ∑ i ∈ range n, diff (A.X T) (line n S T) i = 0 := by
  unfold diff line
  rw [sum_sub_distrib,hc T ht,← sum_mul,slope_sum ((A.row T ht).degree_pos ht),sub_self]

theorem Center.small (ht : 0 < T) (hl : T ≤ 1) (i : ℤ) :
    |A.X T i - slope n S i*T| ≤ scale n*T^5 := by
  have hn := (A.row T ht).degree_pos ht
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu := sum_le_sum (s := range n)
    (fun j _ => uniform_bound A (uniform hn S) ht hl i j)
  have hd := sum_le_sum (s := range n)
    (fun j _ => uniform_bound A (uniform hn S) ht hl j i)
  simp only [uniform,sum_sub_distrib,hc.total ht,sub_zero,zero_sub,sum_const,card_range,
    nsmul_eq_mul] at hu hd
  refine abs_le.mpr ⟨?_,(mul_le_mul_iff_right₀ hp).mp hu⟩
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_neg,neg_le]
  exact hd

omit hc

theorem separated (A : Trajectory n) (ht : 0 < T) (hl : T ≤ 1)
    (hh : scale n * T^4 ≤ 1/n) : Separated (A.X T) (T/n) := by
  apply separated_of_steps
  intro i
  refine le_trans ?_ (gap A ht hl i)
  have h := mul_le_mul_of_nonneg_right hh ht.le
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem speed_bound (A : Trajectory n) (ht : 0 < T) (hl : T ≤ 1)
    (hh : scale n*T^4 ≤ 1/n) {i : ℕ} (hi : i ∈ range n) :
    |A.F T i| ≤ constant n / T^3 :=
  short_force (of_trajectory A ht) hl (separated A ht hl hh) hi

end Cooling

end
end HeatKernel.FirstFoot
