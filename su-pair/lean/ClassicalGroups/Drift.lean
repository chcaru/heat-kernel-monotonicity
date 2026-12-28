/-
Resolving the drift into two convolutions. The extra eigenvalue one
in the odd orthogonal case contributes half an atom.
-/
import ClassicalGroups.SecondMoment

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

def convolution (p : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ range (k+1), p i * p (k-i)

theorem conv_last (p : ℕ → ℝ) (k : ℕ) :
    convolution p k = (∑ i ∈ range k, p i * p (k-i)) + p k * p 0 := by
  rw [convolution,sum_range_succ,tsub_self]

theorem conv_first (p : ℕ → ℝ) (k : ℕ) :
    convolution p k = (∑ i ∈ range k, p (i+1) * p (k-1-i)) + p 0 * p k := by
  rw [convolution,sum_range_succ',tsub_zero]
  simp only [Nat.sub_sub,add_comm 1]

theorem conv_step (p : ℕ → ℝ) (k : ℕ) :
    convolution p (k+1) = (∑ i ∈ range k, p (i+1) * p (k-i)) + 2 * p 0 * p (k+1) := by
  rw [conv_first,sum_range_succ,Nat.add_sub_cancel,tsub_self]
  ring

theorem drift_conv (c : ℝ) (p : ℕ → ℝ) (k : ℕ) :
    drift c p k = (c + 2 * p 0) * (p (k+1) - p k / 2) +
      convolution p k - convolution p (k+1) := by
  have he : (∑ j ∈ range k, (2 * p j * (2 * p (k-1-j)) -
      (4 * p (j+1) - 2 * p j) * (4 * p (k-1-j+1) - 2 * p (k-1-j))) / 4) =
      2 * (∑ j ∈ range k, p j * p (k-j)) + 2 * (∑ j ∈ range k, p (j+1) * p (k-1-j))
      - 4 * (∑ j ∈ range k, p (j+1) * p (k-j)) := by
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [show k-1-j+1 = k-j by have := mem_range.mp hj; omega]
    ring
  rw [drift,he,conv_step]
  linear_combination -(conv_last p k)/2 - (conv_first p k)/2

theorem conv_shift (p : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    convolution (fun j => p j + c) k =
      convolution p k + 2 * c * ∑ j ∈ range (k+1), p j + (k+1:ℝ)*c^2 := by
  have he : (∑ i ∈ range (k+1), p (k-i)) = ∑ j ∈ range (k+1), p j := by
    simpa using sum_range_reflect p (k+1)
  have hh (i) : (p i + c) * (p (k-i) + c) =
      p i * p (k-i) + c * p i + c * p (k-i) + c^2 := by ring
  simp only [convolution,hh,sum_add_distrib,← mul_sum,he,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_succ]
  ring

theorem drift_shift (d e : ℝ) (p : ℕ → ℝ) (k : ℕ) :
    drift (d - (2 * p 0 + e)) (fun i => p i + e/2) k =
      (d-e) * p (k+1) - d/2 * p k + convolution p k - convolution p (k+1) + (d-e)*e/4 := by
  rw [drift_conv,conv_shift,conv_shift,sum_range_succ p (k+1),Nat.cast_succ]
  ring

end Polar
end
end HeatKernel.ClassicalGroups
