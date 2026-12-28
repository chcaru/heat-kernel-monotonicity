/-
Spherical chords. The chord of a pair of isometries is the Frobenius
norm of their difference divided by sqrt 2, in every orthonormal basis.
-/
import ClassicalGroups.Segments

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def spanLength (x : ℝ) := 2 * sin (|x|/2)

theorem span_sq (x : ℝ) : spanLength x ^ 2 = 2 - 2 * cos x := by
  have h := cos_two_mul' (|x|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_abs] at h
  unfold spanLength
  nlinarith [sin_sq_add_cos_sq (|x|/2)]

theorem span_le (x : ℝ) : spanLength x ≤ |x| := by
  unfold spanLength
  linarith [sin_le (show 0 ≤ |x|/2 by positivity)]

theorem span_lower {x : ℝ} (h : |x| ≤ π) : |x| ≤ (π/2) * spanLength x := by
  have hp := pi_pos
  have hh := mul_le_sin (by positivity : 0 ≤ |x|/2) (by linarith)
  field_simp at hh
  unfold spanLength
  linarith

theorem span_nn {x : ℝ} (h : |x| ≤ π) : 0 ≤ spanLength x :=
  nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (span_lower h)) (by positivity)

theorem column_sq (v : OrthonormalBasis κ ℂ E) (i : κ) (P Q : Motion E) :
    ‖P (v i) - Q (v i)‖^2 = 2 - 2 * (⟪P (v i),Q (v i)⟫_ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ),P.norm_map,Q.norm_map,v.orthonormal.norm_eq_one]
  change (1:ℝ)^2 - 2 * Complex.re _ + 1^2 = _
  ring

theorem Resolves.chord_formula {b : OrthonormalBasis ι ℂ E} {P Q : Motion E} {a : ι → ℝ}
    (h : Resolves b P Q a) (v : OrthonormalBasis κ ℂ E) :
    (∑ i, ‖P (v i) - Q (v i)‖^2) = ∑ j, spanLength (a j)^2 := by
  rw [← mix_sum v b (fun j => spanLength (a j)^2)]
  refine sum_congr rfl fun i _ => ?_
  rw [column_sq,h.mixture v]
  simp only [span_sq,mul_sub,sum_sub_distrib,← Finset.sum_mul,overlap_sum,one_mul,mul_left_comm
    (overlap v b i _) 2,← Finset.mul_sum]

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

def chord (P Q : M.El) := √(∑ i, spanLength (M.angles P Q i) ^ 2)

theorem chord_nn (P Q : M.El) : 0 ≤ M.chord P Q := sqrt_nonneg _

theorem chord_eq (P Q : M.El) (b : OrthonormalBasis ι ℂ E) :
    (∑ i, ‖P.val (b i) - Q.val (b i)‖^2) = 2 * M.chord P Q ^ 2 := by
  rw [(M.resolves P Q).chord_formula b,chord,sq_sqrt (by positivity)]
  have he (x : ℝ) : spanLength |x| = spanLength x := by simp [spanLength]
  have h := doubled_hist (M.angles P Q) M.G.extra (fun u => spanLength u ^ 2)
  simpa only [he,show spanLength 0 = 0 by simp [spanLength],ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,add_zero] using h

end Model
end Polar
end
end HeatKernel.ClassicalGroups
