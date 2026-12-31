/-
Sign of the cross term and of the full log-density Hessian against the clipped gradient.
-/
import PolarHeat.ClippedCurrent
import PolarHeat.LogPolarMatrix

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

variable [FiniteDimensional ℝ V]

lemma clip_cross (hm : Mixed c.axes R x) (f : V → ℝ) :
    0 ≤ ⟪gradV f x - clip c f x,matrix R x (clip c f x)⟫ := by
  have hp : clip c f x ∈ orthant c.axes := by
    refine ⟨by rw [c.span]; trivial,fun i => ?_⟩
    rw [axes_clip]
    exact le_max_left _ _
  rw [c.frame.form (by rw [c.span]; trivial)]
  refine sum_nonneg fun i _ => ?_
  have hb := hm.bound c.frame hp i
  rw [axes_clip] at hb
  rw [inner_sub_right,axes_clip,real_inner_comm (gradV f x),gradV_inner]
  rcases le_total 0 (fderiv ℝ f x (c.axes i)) with h|h
  · rw [max_eq_right h,sub_self,zero_div,zero_mul]
  rw [max_eq_left h,mul_zero] at hb
  rw [max_eq_left h,sub_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)) hb

lemma reaction_sign (hn : Natural R n) (hx : PDE.Free R x) (hm : Mixed c.axes R x)
    (f : V → ℝ) : second (log ∘ jac R n) x (clip c f x) (gradV f x) ≤ 0 := by
  rw [log_matrix hn hx,real_inner_comm,neg_nonpos]
  have hh := clip_cross hm f
  rw [inner_sub_left,sub_nonneg] at hh
  exact (matrix_pos _ _ _).trans hh

end
end PolarHeat.Chamber
