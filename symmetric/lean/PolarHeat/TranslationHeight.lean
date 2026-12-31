/-
The translation coordinate has Lipschitz constant one and varies at full speed on each orbit segment.
-/
import PolarHeat.TranslationCocycle

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace Hadamard
variable {D : ℝ} {f : A ≃ᵢ A} {x y z q : A} {t : ℝ}

variable (h : Comparison A) (w : Shift f D)
include h w

lemma Shift.projection (o x y : A) :
    (height f D o y - height f D o x)*D = slope f D x y := by
  rw [height,height,← sub_div,div_mul_cancel₀ _ w.positive.ne',w.cocycle h o x y]
  ring

lemma Shift.lipschitz (o x y : A) : height f D o y - height f D o x ≤ dist x y := by
  apply (mul_le_mul_iff_left₀ w.positive).mp
  rw [w.projection h,slope]
  have e := pow_le_pow_left₀ dist_nonneg (dist_triangle x y (f y)) 2
  rw [w.moves] at e
  linarith only [e]

lemma Shift.at_length (o : A) (a : dist y q = t*D) (b : dist q (f y) = (1-t)*D) :
    height f D o q = height f D o y + t*D := by
  have u := w.lipschitz h o y q
  have v := w.lipschitz h o q (f y)
  rw [w.rise h] at v
  linarith only [u,v,a,b]

/-- Squared distance transverse to the translation. -/
def transverse (f : A ≃ᵢ A) (D : ℝ) (o x y : A) :=
  dist x y ^ 2 - (height f D o y - height f D o x)^2

lemma Shift.invariant (o x y : A) :
    transverse f D o x (f y) = transverse f D o x y := by
  rw [transverse,transverse,w.rise h]
  have he := w.projection h o x y
  rw [slope] at he
  linarith only [he]

end Hadamard

end
end PolarHeat.Riemann
