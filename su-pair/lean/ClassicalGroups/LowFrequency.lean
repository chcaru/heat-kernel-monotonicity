/-
Every low-Casimir term has a central phase with real part at least one half.
-/
import ClassicalGroups.PoleBudget

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem few_boxes (hn : 0 < n) (g : Counts n)
    (h : casimir (base n + draw g) ≤ (n:ℝ)^2/16) :
    1/2 ≤ cosine 1 (base n + draw g) := by
  have hh := (label_charge hn g).trans h
  have hc : (boxes g:ℝ)*8 ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
    linarith
  rw [cos_eq,show ∑ i, (base n + draw g) i =
    (Weyl.degree n:ℤ) + ∑ i, draw g i by
      simp only [Pi.add_apply,sum_add_distrib,base_total],add_sub_cancel_left]
  refine le_trans ?_ one_sub_sq_div_two_le_cos
  have hp := draw_boxes g
  have hs : |(↑(∑ i, draw g i):ℝ)*(2*π)/n| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
      abs_of_pos (by positivity : (0:ℝ) < n),div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left pi_lt_four.le (abs_nonneg (↑(∑ i, draw g i):ℝ))]
  rw [abs_le] at hs
  nlinarith [hs.1,hs.2]

theorem low (hn : 0 < n) (hm : size m ≠ 0) (h : casimir m ≤ (n:ℝ)^2/16) :
    1/2 ≤ cosine 1 m := by
  let σ := Tuple.sort m
  have hs : StrictMono (m ∘ σ) :=
    (Tuple.monotone_sort m).strictMono_of_injective (((nonsingular m).mp hm).comp σ.injective)
  obtain ⟨g,c,hc⟩ := regular hs
  have h1 : casimir (base n + draw g) ≤ (n:ℝ)^2/16 := by
    rw [← energy_shift hn _ c,← hc,Torus.casimir_permute]
    exact h
  have he : cosine 1 m = cosine 1 (m ∘ σ) := by
    rw [cosine,cosine,show ∑ i, (m ∘ σ) i = ∑ i, m i from Equiv.sum_comp _ _]
  rw [he,hc,cos_shift hn]
  exact few_boxes hn g h1
end
end HeatKernel.FirstFoot.LateTime
