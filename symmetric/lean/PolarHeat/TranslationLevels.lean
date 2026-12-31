/-
Every height is reached uniquely with the same transverse distances.
-/
import PolarHeat.TranslationInterpolation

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

lemma Shift.level_int (o y : A) (n : ℤ) :
    ∃ q, height f D o q = height f D o y + n*D ∧
      ∀ x, transverse f D o x q = transverse f D o x y := by
  induction n using Int.induction_on with
  | zero => exact ⟨y,by simp,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨q,a,b⟩ := ih
    refine ⟨f q,?_,fun x => (w.invariant h o x q).trans (b x)⟩
    rw [w.rise h,a,Int.cast_add,Int.cast_one]
    ring
  | pred i ih =>
    obtain ⟨q,a,b⟩ := ih
    refine ⟨f.symm q,?_,fun x => ?_⟩
    · have e := w.rise h o (f.symm q)
      rw [IsometryEquiv.apply_symm_apply,a] at e
      rw [Int.cast_sub,Int.cast_one]
      linarith only [e]
    rw [← w.invariant h o x (f.symm q),IsometryEquiv.apply_symm_apply,b]

lemma Shift.level (o y : A) (r : ℝ) :
    ∃ q, height f D o q = r ∧ ∀ x, transverse f D o x q = transverse f D o x y := by
  let t := (r - height f D o y) / D
  obtain ⟨z,u,v⟩ := w.level_int h o y ⌊t⌋
  have ht : Int.fract t ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
  obtain ⟨q,a,b⟩ := h.between z (f z) ht
  rw [w.moves] at a b
  refine ⟨q,?_,fun x => (w.interpolate h o x ht a b).trans (v x)⟩
  rw [w.at_length h o a b,u,Int.fract,sub_mul]
  have he : t * D = r - height f D o y := div_mul_cancel₀ _ w.positive.ne'
  rw [he]
  ring

end Hadamard

end
end PolarHeat.Riemann
