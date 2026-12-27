/-
Constant term on a circle and the coefficient-by-coefficient positive representation.
-/
import FirstFoot.ContourMeasure
import FirstFoot.ContourFactor
import FirstFoot.LaurentPair

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

open Laurent

variable {J F : ℂ → ℂ} {x : ℝ → ℝ} {n : ℕ} {T c : ℝ} {X B : ℤ → ℝ}

theorem fourier_neg (f : ℤ → ℝ) (t : ℝ) : fourier (-f) t = -fourier f t := by
  simp [fourier,tsum_neg]

theorem coefficient (hr : OrderedLift n T X) (hi : Inside X c)
    (hb : Summable B) (hz : B 0 = 0)
    (hf : ∀ t, F (pt c t) = -fourier (twist B) t) (i : ℤ) :
    (∫ t in Ioo 0 π, (tested F (X i) (pt c t)).re) = weight X c B i * π := by
  let f := twist (fill X c i)
  let g := twist B
  have hs := twist_sum (fill_sum hr hi i)
  have hg := twist_sum hb
  have he (t : ℝ) : tested F (X i) (pt c t) = fourier (-(conv f g)) t := by
    rw [tested,hf,← fill_value hr hi i,fourier_neg,mul hs hg]
    ring
  simp_rw [he]
  rw [average (f := -(conv f g)) (conv_summable hs hg).neg, Pi.neg_apply]
  have heq : conv f g 0 = ct (tail X c i) B := by
    rw [← fill_ct hz]
    unfold f g
    rw [← twist_conv]
    simp [ct,twist]
  rw [heq]
  rfl

theorem Graph.weights (G : Graph J F x) (hr : OrderedLift n T X) (hi : Inside X c)
    (hb : Summable B) (hz : B 0 = 0)
    (hf : ∀ t, F (pt c t) = -fourier (twist B) t) (ht : Inside X (x π)) :
    ArcWeights X (weight X c B) (law F x) x id :=
  G.arc hr.strict ht hi (coefficient hr hi hb hz hf)

end Contour

end
end HeatKernel.FirstFoot
