/-
Equality in the quadrilateral inequality yields an exact first-difference law for squared distance.
-/
import PolarHeat.CliffordMidpoint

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

theorem Shift.rectangle (x y : A) :
    dist x (f y) ^ 2 + dist (f x) y ^ 2 = 2 * dist x y ^ 2 + 2*D^2 := by
  have u := h.quadrilateral x y (f y) (f x)
  rw [dist_comm y (f x),dist_comm (f x) x,w.moves,w.moves,f.dist_eq,dist_comm y x] at u
  have l := h.mid (y := f.symm y) (z := f y) (q := y) x
    (by rw [w.left,w.opposite h]; ring) (by rw [w.moves,w.opposite h]; ring)
  rw [w.opposite h,← f.dist_eq x (f.symm y),IsometryEquiv.apply_symm_apply] at l
  linarith only [u,l]

def slope (f : A ≃ᵢ A) (D : ℝ) (x y : A) :=
  (dist x (f y)^2 - dist x y^2 - D^2) / 2

lemma Shift.skew (x y : A) : slope f D y x = - slope f D x y := by
  rw [slope,slope,dist_comm y (f x),dist_comm y x]
  linarith only [w.rectangle h x y]

lemma Shift.increment (x y : A) : slope f D x (f y) = slope f D x y + D^2 := by
  have he := w.rectangle h x (f y)
  rw [f.dist_eq] at he
  unfold slope
  linarith only [he]

lemma Shift.zero (x : A) : slope f D x x = 0 := by
  linarith only [w.skew h x x]

end Hadamard

end
end PolarHeat.Riemann
