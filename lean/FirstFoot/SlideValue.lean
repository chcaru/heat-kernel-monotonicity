/-
Recenter a Laurent series without losing a real or complex exponential moment.
-/
import FirstFoot.SlideRadial
import FirstFoot.WrTurn

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets IntegerLaw Laurent Contour RayCount Sampling

variable {n : ℕ} {X f : ℤ → ℝ} {T : ℝ}

theorem stretch_slide (p : ℤ) (x : ℝ) (f : ℤ → ℝ) :
    stretch x (slide p f) = exp (-p*x) • slide p (stretch x f) := by
  funext i
  simp only [stretch,slide,Int.cast_add,Pi.smul_apply,smul_eq_mul,← mul_assoc,← exp_add]
  congr 2
  ring

theorem slide_sum {f : ℤ → ℝ} (hf : Summable f) (p : ℤ) : Summable (slide p f) :=
  (Equiv.addRight p).summable_iff.mpr hf

theorem rapid_slide (hf : Rapid f) (p : ℤ) : Rapid (slide p f) := by
  intro x
  rw [stretch_slide]
  exact (slide_sum (hf x) p).mul_left _

theorem value_slide (f : ℤ → ℝ) (p : ℤ) (c x : ℝ) :
    value c (slide p f) x = exp (-p*(x-c))*value c f x := by
  simp only [value,series_real,Complex.ofReal_re,stretch_slide,totalSum,Pi.smul_apply,smul_eq_mul,
    tsum_mul_left]
  rw [show (∑' i : ℤ, slide p (stretch (x-c) f) i) = ∑' i : ℤ, stretch (x-c) f i from
    (Equiv.addRight p).tsum_eq (stretch (x-c) f)]

theorem slide_bits (hr : OrderedLift n T X) (ht : 0 < T) (p : ℕ) (c : ℝ) :
    ((hr.slide p).bits ht c).mass = slide p (hr.bits ht c).mass := by
  apply determine (c := c) (law_rapid ((hr.slide p).summable_odds ht) c)
    (rapid_slide (law_rapid (hr.summable_odds ht) c) p)
  intro x
  rw [value_slide]
  change (canon ((hr.slide p).summable_odds ht) c x).re =
    _ * (canon (hr.summable_odds ht) c x).re
  rw [canon_real,canon_real,Complex.ofReal_re,Complex.ofReal_re,radial_slide hr ht p c x,Int.cast_natCast]

end Wronskians

end
end HeatKernel.FirstFoot
