/-
Summing the traceless lifts at the pole gives the exact leading
term with exponentially small error. The cost two in the exponent
comes from a shortest nonzero pair of integer shifts.
-/
import MatrixHeat.LiftEstimate

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Lattice

variable {n : ℕ} {u : Vec n} {t : ℝ}

def remainder (n : ℕ) (T : ℝ) :=
  T^degree n * exp ((1-T)*2) * (∑' v : Fiber n 0, major v.val)

theorem remainder_bound (n : ℕ) {T : ℝ} (ht : 1 ≤ T) :
    |level (consecutive n) T 0 0 - factorials n| ≤ remainder n T := by
  classical
  let z : Fiber n 0 := ⟨0,by simp⟩
  have hs := (summation (consecutive n) 0 (zero_lt_one.trans_le ht) 0).sub
    (hasSum_ite_eq z (factorials n))
  have hh := ((major_sum n).subtype (fun v => ∑ i, v i = 0)).hasSum.mul_left
    (T^degree n * exp ((1-T)*2))
  rw [← Real.norm_eq_abs]
  refine hs.norm_le_of_bounded hh fun v => ?_
  by_cases h : v = z
  · subst v
    have hu : lifted (consecutive n) T 0 z.val = factorials n := unmoved T n
    simp only [hu,if_true,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans ht) _) (exp_pos _).le)
      (major_nonneg _)
  simp only [if_neg h,sub_zero,Real.norm_eq_abs]
  exact lift_bound ht v fun he => h (Subtype.ext he)

theorem remainder_limit (n : ℕ) : Tendsto (remainder n) atTop (𝓝 0) := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (degree n) 2 (by norm_num)
  have hl := (he.mul_const (exp 2)).mul_const (∑' v : Fiber n 0, major v.val)
  simp only [zero_mul,rpow_natCast] at hl
  refine hl.congr fun T => ?_
  rw [remainder,mul_assoc (T^degree n),← exp_add]
  ring_nf

theorem level_limit (n : ℕ) :
    Tendsto (fun T => level (consecutive n) T 0 0) atTop (𝓝 (factorials n)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_ge_atTop (1:ℝ),(remainder_limit n).eventually (gt_mem_nhds he)]
    with T ht hl
  rw [Real.dist_eq]
  exact (remainder_bound n ht).trans_lt hl

theorem wrap_limit (n : ℕ) :
    Tendsto (fun T => wrap T (0:Vec n)) atTop (𝓝 ((π^degree n)⁻¹)) := by
  have ho : orders (0:Vec n) = consecutive n := orders_const _
  have hf := (factorials_pos n).ne'
  have hc : factorials n / normal (0:Vec n) = (π^degree n)⁻¹ := by
    rw [normal_origin]
    field_simp
  simpa only [wrap,ho,hc] using (level_limit n).div_const (normal (0:Vec n))

end
end HeatKernel.FirstFoot.MatrixHeat
