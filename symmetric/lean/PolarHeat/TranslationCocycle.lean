/-
The triangle inequality for distant translates forces additivity of the linear coefficient.
-/
import PolarHeat.TranslationPowers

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

lemma Shift.subadditive (x y z : A) :
    slope f D x z ≤ slope f D x y + slope f D y z := by
  apply slope_le (c := (2*dist x y^2 + 2*dist y z^2 - dist x z^2)/4)
  intro n
  have u := pow_le_pow_left₀ dist_nonneg
    (dist_triangle x (f^[n] y) (f^[n+n] z)) 2
  have v : dist x (f^[n+n] z)^2 ≤ 2*dist x (f^[n] y)^2 + 2*dist y (f^[n] z)^2 := by
    have d : dist (f^[n] y) (f^[n+n] z) = dist y (f^[n] z) := by
      rw [iterate_add_apply,power_dist]
    rw [d] at u
    nlinarith only [u,sq_nonneg (dist x (f^[n] y) - dist y (f^[n] z))]
  rw [w.distance_power h,w.distance_power h,w.distance_power h,Nat.cast_add] at v
  linarith only [v]

theorem Shift.cocycle (x y z : A) :
    slope f D x z = slope f D x y + slope f D y z := by
  apply le_antisymm (w.subadditive h x y z)
  linarith only [w.subadditive h x z y,w.skew h y z]

def height (f : A ≃ᵢ A) (D : ℝ) (o x : A) := slope f D o x / D

theorem Shift.rise (o x : A) : height f D o (f x) = height f D o x + D := by
  rw [height,height,w.increment h]
  have he := w.positive.ne'
  field_simp

end Hadamard

end
end PolarHeat.Riemann
