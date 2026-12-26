/-
Each coefficient is strictly positive. Integrate the product of the two pointwise positive factors.
-/
import FirstFoot.ContourCoefficient
import FirstFoot.FreeGraph
import FirstFoot.ContourImplicit
import FirstFoot.ContourPotential

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Contour

open Laurent Set MeasureTheory

variable {J F : ℂ → ℂ} {x : ℝ → ℝ} {n : ℕ} {T c : ℝ} {X B : ℤ → ℝ}

theorem Graph.strict_weight (G : Graph J F x) (hr : OrderedLift n T X) (hi : Inside X c)
    (hb : Summable B) (hz : B 0 = 0)
    (hf : ∀ t, F (pt c t) = -fourier (twist B) t) (ht : Inside X (x π)) (i : ℤ) :
    0 < weight X c B i := by
  obtain ⟨hs,he⟩ := G.segment hr.strict ht hi i
  rw [coefficient hr hi hb hz hf,mul_div_cancel_right₀ _ pi_pos.ne'] at he
  rw [← he]
  let a := fun t => density F x t * Circle.k (cos t) (X i-x t)
  have hp (t : ℝ) (hu : t ∈ Ioo 0 π) : 0 < a t :=
    mul_pos (G.positive hu) ((Circle.valid_cos (Ioo_subset_Ico_self hu)).pos _)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 π)] a :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t hu => (hp t hu).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hs).mpr
  refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr pi_pos)) (measure_mono ?_)
  exact fun t hu => ⟨(hp t hu).ne',hu⟩

end Contour

end
end HeatKernel.FirstFoot
