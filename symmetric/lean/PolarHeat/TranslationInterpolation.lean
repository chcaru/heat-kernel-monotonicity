/-
Comparison in the two adjacent translates gives exact interpolation of the transverse distances.
-/
import PolarHeat.TranslationHeight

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

lemma Shift.interpolate_le (o x : A) (ht : t ∈ Icc (0:ℝ) 1)
    (a : dist y q = t*D) (b : dist q (f y) = (1-t)*D) :
    transverse f D o x q ≤ transverse f D o x y := by
  have p := h.convex x y (f y) q t ht (by rwa [w.moves]) (by rwa [w.moves])
  rw [w.moves] at p
  have e := congrArg (t * ·) (w.invariant h o x y)
  unfold transverse at e ⊢
  rw [w.at_length h o a b]
  rw [w.rise h] at e
  linarith only [p,e]

lemma Shift.interpolate (o x : A) (ht : t ∈ Icc (0:ℝ) 1)
    (a : dist y q = t*D) (b : dist q (f y) = (1-t)*D) :
    transverse f D o x q = transverse f D o x y := by
  refine le_antisymm (w.interpolate_le h o x ht a b) ?_
  have u := w.interpolate_le h o x (y := q) (q := f y)
    (show 1-t ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩) b
    (by rw [f.dist_eq,a,sub_sub_cancel])
  rw [w.invariant h] at u
  exact u

end Hadamard

end
end PolarHeat.Riemann
