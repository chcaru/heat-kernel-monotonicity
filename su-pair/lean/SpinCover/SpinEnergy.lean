/-
Dissipation and a time-uniform gradient energy estimate for polynomial data.
-/
import SpinCover.SpinReciprocity

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def Frame.gradient (a : Frame n) (f : Space n) :=
  ∑ i, energy (field (a.V i) f)

theorem Frame.gradient_nn (a : Frame n) (f : Space n) : 0 ≤ a.gradient f :=
  sum_nonneg fun _ _ => energy_nonneg _

theorem Frame.gradient_eq (a : Frame n) (hf : Twice f) :
    pairing (a.lap f) f = -a.gradient f := by
  simp only [Frame.lap,map_sum,LinearMap.sum_apply,Frame.gradient,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => ((hf (a.V i)).2 (a.V i)).parts (hf (a.V i)).1

namespace Flow

theorem quadratic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {U : ℝ → E} {v : E} (h : HasDerivAt U v s) :
    HasDerivAt (fun t => B (U t) (U t)) (B v (U s) + B (U s) v) s :=
  (B.hasFDerivAt.comp_hasDerivAt s h).clm_apply h

theorem energy_rate (p : Flow a m u) (s : ℝ) :
    HasDerivAt (fun t => energy (u t)) (-2*a.gradient (u s)) s := by
  have h := quadratic (E:=Space n) productForm (p.deriv s)
  apply h.congr_deriv
  change pairing (a.lap (u s)) (u s) + pairing (u s) (a.lap (u s)) = _
  rw [pair_symm (a.lap (u s)),a.gradient_eq (tower_twice (p.mem _))]
  ring

theorem contracts (p : Flow a m u) : Antitone (fun t => energy (u t)) :=
  antitone_of_deriv_nonpos (fun t => (p.energy_rate t).differentiableAt) fun t => by
    rw [(p.energy_rate t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (a.gradient_nn _)

theorem gradient_bound (p : Flow a m u) (hn : 0 < n) (he : Even n)
    (hst : s < t) : a.gradient (u t) ≤ energy (u s) / (2*(t-s)) := by
  obtain ⟨r,hr,h⟩ := exists_hasDerivAt_eq_slope (fun y => energy (u y))
    (fun y => -2 * a.gradient (u y)) hst
    (fun y _ => (p.energy_rate y).continuousAt.continuousWithinAt) (fun y _ => p.energy_rate y)
  have hd : a.gradient (u t) ≤ a.gradient (u r) :=
    sum_le_sum fun i _ => (p.field_flow hn he (a.V i)).contracts hr.2.le
  have hs := sub_pos.mpr hst
  rw [eq_div_iff hs.ne'] at h
  apply hd.trans
  rw [le_div_iff₀ (by positivity)]
  linarith [energy_nonneg (u t)]

theorem agree (p : Flow a m u) (q : Flow a k v) (h : u 0 = v 0) (ht : 0 ≤ t) :
    u t = v t := by
  have hh := ((p.raise (le_max_left m k)).sub (q.raise (le_max_right m k))).contracts ht
  change energy (u t-v t) ≤ energy (u 0-v 0) at hh
  rw [h,sub_self,show energy (0 : Space n) = 0 from (pairing _).map_zero] at hh
  exact sub_eq_zero.mp (energy_zero (le_antisymm hh (energy_nonneg _)))

end Flow
end
end HeatKernel.Spin
