/-
Two test lines in each translated gap suffice for the growth estimate.
-/
import FirstFoot.SampleCompare

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {n : ℕ} {T : ℝ} {X U : ℤ → ℝ}

def spacing (X : ℤ → ℝ) := (X 1-X 0)/6
def firstLine (X : ℤ → ℝ) := X 0+2*spacing X
def lastLine (X : ℤ → ℝ) := X 0+4*spacing X

theorem spacing_pos (hr : OrderedLift n T X) : 0 < spacing X :=
  div_pos (sub_pos.mpr (hr.strict (by decide : (0:ℤ)<1))) (by norm_num)

theorem choose_line (hr : OrderedLift n T X) (hg : Gaps X U) (j : ℤ) :
    ∃ y, (y = firstLine X ∨ y = lastLine X) ∧
      ∀ i, spacing X ≤ |y+j*(2*T)-U i| := by
  let m := j*(n:ℤ)
  have hl : X m = X 0+j*(2*T) := by simpa [m] using hr.shift_int 0 j
  have hu : X (m+1) = X 1+j*(2*T) := by rw [add_comm]; exact hr.shift_int _ _
  have hp := spacing_pos hr
  have he : X 1 = X 0 + 6*spacing X := by unfold spacing; ring
  obtain ⟨y,hy,hc⟩ : ∃ y, (y = firstLine X ∨ y = lastLine X) ∧
      spacing X ≤ |y+j*(2*T)-U (m+1)| := by
    rcases le_total (U (m+1)) (X 0+3*spacing X+j*(2*T)) with h|h
    · refine ⟨_,.inr rfl,le_trans ?_ (le_abs_self _)⟩
      unfold lastLine
      linarith only [h]
    refine ⟨_,.inl rfl,le_trans ?_ (neg_le_abs _)⟩
    unfold firstLine
    linarith only [h]
  refine ⟨y,hy,fun i => ?_⟩
  rcases lt_trichotomy i (m+1) with hi|hi|hi
  · have h := (hg.strict.monotone (show i ≤ m by omega)).trans_lt (hg m).2
    refine le_trans ?_ (le_abs_self _)
    rcases hy with rfl|rfl <;> simp only [firstLine,lastLine] <;> linarith only [h,hl,hp]
  · rwa [hi]
  have h := (hr.strict.monotone (show m+1 ≤ i-1 by omega)).trans_lt (hg i).1
  refine le_trans ?_ (neg_le_abs _)
  rcases hy with rfl|rfl <;> simp only [firstLine,lastLine] <;> linarith only [h,hu,he,hp]

theorem high_lines (hr : OrderedLift n T X) (ht : 0 < T)
    (hx : Tails X) (hu : Tails U) (hg : Gaps X U) (c : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ j : ℤ, ∃ y, (y = firstLine X ∨ y = lastLine X) ∧
      ∀ t, a * radial hu c (y+j*(2*T)) ≤ ‖canon hu c (pt (y+j*(2*T)) t)‖ := by
  let b := exp (2*T)*max (cloud X (firstLine X)) (cloud X (lastLine X))
  have hd := spacing_pos hr
  have hp : Function.Periodic (cloud X) (2*T) := cloud_period hr
  refine ⟨exp (-(cost (spacing X)*b)),exp_pos _,fun j => ?_⟩
  obtain ⟨y,hy,h⟩ := choose_line hr hg j
  have hb : cloud U (y+j*(2*T)) ≤ b := by
    refine (cloud_bound hr ht hx hu hg _).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    rw [hp.int_mul j y]
    rcases hy with rfl|rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  refine ⟨y,hy,fun t => ?_⟩
  rw [canon_eval,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radial_pos _ _ _),mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (far hu hd h t)) (radial_pos _ _ _).le
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hb (cost_pos hd).le))

end Sampling

end
end HeatKernel.FirstFoot
