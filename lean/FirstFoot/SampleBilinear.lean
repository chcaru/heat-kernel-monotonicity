/-
The bilinear identity implies the samples and the required growth simultaneously.
-/
import FirstFoot.SampleLinear
import FirstFoot.SampleTheorem

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {X : ℤ → ℝ} {n : ℕ} {T c : ℝ} {F W : ℂ → ℂ} {s b : ℂ}

theorem from_bracket (hx : Tails X) (hr : OrderedLift n T X) (ht : 0 < T)
    (hd : Differentiable ℂ F) (hp : Rolls F) (hc : Centered c F)
    (ha : ∀ x : ℝ, (F x).im = 0) (hb : ∀ x, (F (pt x π)).im = 0)
    (h : Bracket (canon hx c) F W s) (hs : s ≠ 0)
    (hw : Multiplier W (2*n) T b) (hw' : ∀ i, 0 < (W (pt (X i) π)).re) :
    ∃ U : ℤ → ℝ, Gaps X U ∧ Splits U c F := by
  have hn (x : ℝ) : canon hx c x ≠ 0 := by
    rw [canon_real]
    exact Complex.ofReal_ne_zero.mpr (radial_pos _ _ _).ne'
  obtain ⟨a,ha',hu⟩ := canon_multiplier hx hr c
  have hv := Complex.ofReal_ne_zero.mpr ha'.ne'
  obtain ⟨_,d,hf⟩ := drift (canon_entire hx c) hd hn h hs (rolls_series _ _) hp hu hw hv
  refine sampling hr ht hx hd hp hc ha hb ?_ (drift_growth hx ht hd hp hu hf hv)
  intro i
  have hh := hw' i
  simpa only [← h (pt (X i) π),vanishes,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul,sub_zero,zero_add] using hh

end Sampling

end
end HeatKernel.FirstFoot
