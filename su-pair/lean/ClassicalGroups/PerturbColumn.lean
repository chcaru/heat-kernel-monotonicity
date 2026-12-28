/-
A periodic unit column can be moved to avoid the coordinate antipode, fixing earlier axes.
-/
import ClassicalGroups.SphereSegment

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open scoped Matrix.Norms.L2Operator ComplexConjugate unitInterval
open Matrix

variable {n : ℕ} {x y : Fin n → ℂ}

def pin (i : Fin n) (x : Column n) (w : ℂ) :=
  x + Pi.single i (w-x i)

theorem pin_at (i : Fin n) (x : Column n) (w : ℂ) : pin i x w i = w := by
  simp [pin]

theorem pin_off (i : Fin n) (hx : Full x) {w : ℂ} (h : ‖w-x i‖ < 1) :
    Off x (pin i x w) := by
  intro a b ha hb hab he
  rw [pin,smul_add,← add_assoc,← add_smul,add_eq_zero_iff_eq_neg] at he
  have hn : size (Pi.single i (w-x i) : Column n) = ‖w-x i‖ := by
    unfold size
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have ht := congrArg size he
  rw [← neg_smul,size_smul,size_smul,hx.one,hn,abs_of_pos hab,abs_neg,abs_of_nonneg hb] at ht
  rcases hb.eq_or_lt with rfl|hb
  · linarith
  · linarith [mul_lt_mul_of_pos_left h hb]

def axis (k : Fin n) : Column n := Pi.single k 1

theorem axis_full (k : Fin n) : Full (axis k) := by
  simp [Full,axis]

theorem axis_off (i k : Fin n) (hi : i ≠ k) (hx : x i ≠ 0) :
    Off x (axis k) := by
  intro a b ha _ hab he
  have h0 := congrFun he i
  simp [axis,hi,Complex.real_smul,hx] at h0
  have h1 := congrFun he k
  simp [axis,Complex.real_smul,h0] at h1
  linarith

theorem last_avoids (i : Fin n) (x : I → Column n) (hc : Continuous x)
    (hf : ∀ t, Full (x t)) (he : x 0 = x 1) :
    ∃ w : I → ℂ, Continuous w ∧ w 0 = w 1 ∧
      ∀ t, w t ≠ 0 ∧ Off (x t) (pin i (x t) (w t)) := by
  obtain ⟨w,hw,hw',hh⟩ := move_complex (f := fun t => x t i) (by fun_prop) (by rw [he])
  exact ⟨w,hw,hw',fun t => ⟨(hh t).1,pin_off _ (hf t) (hh t).2⟩⟩
end
end HeatKernel.FirstFoot.Cover
