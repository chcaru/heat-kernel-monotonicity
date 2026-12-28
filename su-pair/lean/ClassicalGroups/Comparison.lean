/-
Uniform comparison of angular distance and ambient chord near the diagonal.
-/
import ClassicalGroups.Chord

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

theorem span_local {a : ℝ} (ha : 1 < a) :
    ∃ δ > 0, ∀ {x : ℝ}, |x| < δ → |x| ≤ a * spanLength x := by
  have h : ∀ᶠ y : ℝ in 𝓝 0, 1 < a * sinc y :=
    (continuousAt_const.mul (continuous_sinc.continuousAt (x := 0))) (lt_mem_nhds (by
      simpa only [Pi.mul_apply,sinc_zero,mul_one] using ha))
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,fun {x} hx => ?_⟩
  rcases (abs_nonneg x).eq_or_lt with hz|hz
  · simp [spanLength,← hz]
  have hh := he (y := |x|/2) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith)
  rw [sinc,if_neg (by positivity),← mul_div_assoc] at hh
  have hp := (lt_div_iff₀ (by positivity)).mp hh
  unfold spanLength
  linarith

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

theorem chord_le (P Q : M.El) : M.chord P Q ≤ M.dist P Q := by
  unfold dist chord
  apply sqrt_le_sqrt
  refine sum_le_sum fun i _ => ?_
  exact (pow_le_pow_left₀ (span_nn (M.angles_bound _ _ _)) (span_le _) 2).trans_eq (sq_abs _)

theorem angle_le (P Q : M.El) (i : Fin M.r) : |M.angles P Q i| ≤ M.dist P Q := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun j => M.angles P Q j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem dist_le_of_angles (P Q : M.El) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, |M.angles P Q i| ≤ a * spanLength (M.angles P Q i)) :
    M.dist P Q ≤ a * M.chord P Q := by
  apply sqrt_le_iff.mpr
  refine ⟨mul_nonneg ha (M.chord_nn _ _),?_⟩
  rw [mul_pow,chord,sq_sqrt (by positivity),mul_sum]
  exact sum_le_sum fun i _ => by
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem chord_lower (P Q : M.El) : M.dist P Q ≤ (π/2) * M.chord P Q :=
  M.dist_le_of_angles P Q (by positivity) fun i => span_lower (M.angles_bound _ _ i)

theorem chord_local {a : ℝ} (ha : 1 < a) :
    ∃ δ > 0, ∀ P Q : M.El, M.dist P Q < δ → M.dist P Q ≤ a * M.chord P Q := by
  obtain ⟨δ,hδ,he⟩ := span_local ha
  exact ⟨δ,hδ,fun P Q h => M.dist_le_of_angles P Q (by linarith)
    fun i => he ((M.angle_le P Q i).trans_lt h)⟩
end Model

end Polar
end
end HeatKernel.ClassicalGroups
