/-
A smooth cutoff across an affine wall. The derivative times the distance to the wall stays bounded at every scale.
-/
import PolarHeat.PositiveShift
import PolarHeat.Fold

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

lemma transition_flat (ht : t ≤ 0 ∨ 1 ≤ t) : deriv smoothTransition t = 0 := by
  rcases ht with ht|ht
  · apply IsLocalMin.deriv_eq_zero
    exact Eventually.of_forall fun y => le_trans (smoothTransition.zero_of_nonpos ht).le
      (smoothTransition.nonneg y)
  apply IsLocalMax.deriv_eq_zero
  exact Eventually.of_forall fun y => le_trans (smoothTransition.le_one y)
    (smoothTransition.one_of_one_le ht).ge

lemma transition_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |deriv smoothTransition u| * |u| ≤ B := by
  have hc : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hc.continuous_deriv le_rfl).continuousOn)
  refine ⟨|M|,abs_nonneg _,fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc (0:ℝ) 1
  · rw [abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans
      ((show |deriv smoothTransition u| ≤ M by simpa using hm u hu).trans (le_abs_self _))
  rw [transition_flat (t := u) (by by_contra! h; exact hu ⟨h.1.le,h.2.le⟩),abs_zero,zero_mul]
  exact abs_nonneg _

def gap (w : Mirror V) (x : V) := ⟪w.n,x⟫ - w.cut

def tube (w : Mirror V) (t : ℝ) (x : V) := smoothTransition (t * gap w x)

lemma tube_smooth (w : Mirror V) (t : ℝ) : ContDiff ℝ ∞ (tube w t) := by
  unfold tube gap
  exact smoothTransition.contDiff.comp (contDiff_const.mul
    ((innerSL ℝ w.n).contDiff.sub contDiff_const))

end
end PolarHeat.Chamber
