/-
All three determinant sizes acquire the same integral power on moving the reference coefficient.
-/
import FirstFoot.SlideValue
import FirstFoot.WrProducts

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets IntegerLaw Laurent Contour RayCount Sampling

variable {m n : ℕ} {X : Jets.Path m} {f g : Heat m} {s t : ℝ}

theorem slide_factor (P : ℤ → ℝ) (p : ℕ) (s c x : ℝ) :
    exp (-↑p*c) * exp ((s+p+1)*x) * value c (slide p P) x =
      exp ((s+1)*x) * value c P x := by
  rw [value_slide,Int.cast_natCast,← mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

theorem Products.labels (h : Products X s f g) (ht : 0 < t) (c : ℝ) (p : ℕ) :
    ∃ u : ℝ, 0 < u ∧ ∀ x, f.eval t x = u*exp ((s+p+1)*x)*
      value c (((X.row t ht).slide p).bits ht c).mass x := by
  obtain ⟨u,hu,he⟩ := h.tilt ht c
  refine ⟨u*exp (-↑p*c),by positivity,fun x => ?_⟩
  rw [he,slide_bits (X.row t ht) ht p c,mul_assoc u,mul_assoc u,mul_assoc u,slide_factor]
  rfl

theorem rapid_bits {X' : ℤ → ℝ} (hr : OrderedLift n t X') (ht : 0 < t) (c : ℝ) :
    Rapid (hr.bits ht c).mass := law_rapid (hr.summable_odds ht) c

end Wronskians

end
end HeatKernel.FirstFoot
