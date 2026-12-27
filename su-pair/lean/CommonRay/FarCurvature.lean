/-
Uniform large-time bounds for the second derivative on the whole
one-parameter family of axes. A convolution of first derivatives
at half time gives the exact spectral rate.
-/
import CommonRay.CurvatureDecay
import CommonRay.EdgeLine

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {X : Mat n} {s t r : ℝ}
variable {a : ℝ}

theorem axis_affine (d : ℕ) (y : ℝ) : axis d y = axis d 0 + y • tangentEdge d := by
  have hh := lift_line d 0 y
  rw [zero_add] at hh
  apply sub_eq_iff_eq_add'.mp
  rw [axis,axis,tangentEdge,← generator_smul,← generator_diff,← hh,add_sub_cancel_left]

theorem axis_cont (d : ℕ) : Continuous (axis d) := by
  rw [show axis d = fun y => axis d 0 + y • tangentEdge d from funext (axis_affine d)]
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem axis_cost (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.Icc (0:ℝ) 1, cost (axis d y) ≤ C := by
  have hc : Continuous (fun y => cost (axis d y)) :=
    Complex.continuous_re.comp ((axis_cont d).mul (axis_cont d)).matrix_trace.neg
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩ hc.continuousOn
  exact ⟨_,cost_nonnegative (axis_tangent d z),fun _ hy => hz hy⟩

theorem rate_from (hn : 2 ≤ n) (ha : 0 < a) (hX : Tangent X) :
    let hp : 0 < n := by omega
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, a ≤ t → ∀ g : SU n, |velocity hp X t g| ≤ C * fast n t := by
  have hp : 0 < n := by omega
  obtain ⟨B,hb,he⟩ := compact_bound hp (f := groupDiff hp X a) (groupDiff_cont hp ha X)
  refine ⟨B/factor n a 0,div_nonneg hb (factor_pos _ _ _).le,fun t ht g => ?_⟩
  have hu : factor n a t * fast n t = factor n a 0 := by
    rw [factor,factor,fast,mul_right_comm,← exp_add]
    ring_nf
  have hh := he (index ht) g
  rw [groupDiff_eq hn ha ht hX g,abs_mul,abs_of_pos (factor_pos _ _ _)] at hh
  apply le_of_mul_le_mul_left _ (factor_pos n a t)
  rw [mul_left_comm,hu,div_mul_cancel₀ _ (factor_pos _ _ _).ne']
  exact hh

theorem axis_rate (d : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, a ≤ t → ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ g,
      |velocity (by omega) (axis d y) t g| ≤ C * fast (d+2) t := by
  obtain ⟨A,hA,h₁⟩ := rate_from (by omega) ha (axis_tangent d 0)
  obtain ⟨B,hB,h₂⟩ := rate_from (by omega) ha (edge_tangent d)
  have hp : 0 < d+2 := by omega
  refine ⟨A+B,add_nonneg hA hB,fun t ht y hy g => ?_⟩
  have he : velocity hp (axis d y) t g =
      velocity hp (axis d 0) t g + y * velocity hp (tangentEdge d) t g := by
    rw [axis_affine]
    simp only [velocity,MatrixHeat.diff,mul_add,mul_smul_comm,map_add,map_smul,
      Complex.add_re,Complex.smul_re,smul_eq_mul]
  rw [he,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h₁ _ ht _) ?_)
  rw [abs_mul,abs_of_nonneg hy.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hy.2).trans (h₂ _ ht _)

theorem axis_far (d : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, a ≤ t → ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ g,
      |bending (by omega) (axis d y) t g| ≤ C * fast (d+2) t := by
  obtain ⟨C,_,hc⟩ := axis_rate d (half_pos ha)
  have hp : 0 < d+2 := by omega
  refine ⟨C^2,sq_nonneg _,fun t ht y hy g => ?_⟩
  have hv (x : SU (d+2)) := hc (t/2) (div_le_div_of_nonneg_right ht (by norm_num)) y hy x
  have he := norm_integral_le_of_norm_le_const (μ := haar hp)
    (f := fun x => velocity hp (axis d y) (t/2) x * velocity hp (axis d y) (t/2) (g*x))
    (C := C^2 * fast (d+2) t) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul,show C^2 * fast (d+2) t =
        (C * fast (d+2) (t/2)) * (C * fast (d+2) (t/2)) by
          rw [← sq,mul_pow,fast,fast,sq (exp _),← exp_add]
          ring_nf]
      exact mul_le_mul (hv x) (hv (g*x)) (abs_nonneg _) ((abs_nonneg _).trans (hv x)))
  rw [shifted_second hp (half_pos (ha.trans_le ht)) (axis_tangent d y),add_halves,norm_neg,
    Real.norm_eq_abs,probReal_univ,mul_one] at he
  exact he

end
end HeatKernel.FirstFoot.CommonRay
