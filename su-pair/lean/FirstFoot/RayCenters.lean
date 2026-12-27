/-
A linear envelope for the pairs reflected about label minus one half.
-/
import FirstFoot.RayRise
import FirstFoot.Ordered

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ}

def foldedIndex (n : ℕ) (i : ℤ) := min (i%n) (-1+n-i%n)

theorem fold_mem (hn : 4 ≤ n) (i : ℤ) : foldedIndex n i ∈ representatives n (-1) := by
  have h0 := Int.emod_nonneg i (show (n:ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos i (show 0 < (n:ℤ) by omega)
  rw [mem_reps,foldedIndex]
  omega

theorem fold_eq (hr : OrderedLift n T X) (i : ℤ) :
    pairCenter X (-1) (foldedIndex n i) = pairCenter X (-1) i := by
  rw [foldedIndex,hr.center_min,hr.center_mod]

theorem envelope (m : Motion n) (s b : ℝ)
    (he : ∀ i ∈ representatives n (-1), s*profile n m.turn.val (-1) i ≤ b)
    (ht : 0 < T) (k : ℤ) : s*pairCenter (m.X T) (-1) k ≤ b*T := by
  have hn := m.degree
  rw [← fold_eq (m.row T ht).toOrderedLift k,← sub_nonpos]
  refine family_barrier (representatives n (-1))
    (fun i t => s * pairCenter (m.X t) (-1) i - b*t)
    (fun i t => s * pairCenter (m.v t) (-1) i - b)
    (fun i t => s * pairCenter (m.F t) (-1) i)
    (fun i _ => (continuousOn_const.mul (m.continuous_center (-1) i)).sub
      (continuousOn_const.mul continuousOn_id))
    (fun i _ => by simp [pairCenter,m.zero]) ?_ ?_
    (fun i _ t ht' => ((m.accel_center (-1) i t ht').const_mul s).sub_const b)
    ?_ _ (fold_mem hn k) T ht
  · intro i hi ε hε
    have hl := (m.terminal_center (a := -1) le_rfl (by omega) i hi).const_mul s
    have hh := hl.eventually (eventually_lt_nhds
      (show s * profile n m.turn.val (-1) i < b + ε by linarith only [he i hi,hε]))
    filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with t h ht'
    rw [sub_div,mul_div_cancel_right₀ _ ht'.ne',mul_div_assoc]
    linarith only [h]
  · intro i _ t ht'
    have hd := ((m.velocity_center (-1) i t ht').const_mul s).fun_sub
      ((hasDerivAt_id' t).const_mul b)
    rw [mul_one] at hd
    exact hd
  intro i _ t ht' _ hm
  have hr := m.row t ht'
  have hmax (j : ℤ) : s * pairCenter (m.X t) (-1) j ≤ s * pairCenter (m.X t) (-1) i := by
    rw [← fold_eq hr.toOrderedLift j]
    exact (sub_le_sub_iff_right _).mp (hm _ (fold_mem hn j))
  have hf := (m.law t ht').center (-1) i
  rcases lt_trichotomy 0 s with hs|hs|hs
  · refine mul_nonneg hs.le ?_
    have hu := hf.nonneg (fun j => hr.pull_nonneg (le_of_mul_le_mul_left (hmax j) hs))
    linarith only [hu]
  · simp [← hs]
  refine mul_nonneg_of_nonpos_of_nonpos hs.le ?_
  have hl := hf.nonpos (fun j => hr.pull_nonpos
    (by by_contra! h; exact (hmax j).not_gt (mul_lt_mul_of_neg_left h hs)))
  linarith only [hl]

theorem center_bounds (m : Motion n) (ht : 0 < T) (i : ℤ) :
    0 ≤ pairCenter (m.X T) (-1) i ∧ pairCenter (m.X T) (-1) i ≤ foot n*T := by
  have hn := m.degree
  have hp := m.turn.pos
  have hb := m.turn.le_foot
  have hr (j : ℤ) (hj : j ∈ representatives n (-1)) :
      0 ≤ profile n m.turn.val (-1) j ∧ profile n m.turn.val (-1) j ≤ foot n := by
    rw [mem_reps] at hj
    unfold profile
    split_ifs <;> first | omega | constructor <;> linarith
  have hl := envelope m (-1) 0 (fun j hj => by linarith only [(hr j hj).1]) ht i
  have hu := envelope m 1 (foot n) (fun j hj => by linarith only [(hr j hj).2]) ht i
  constructor <;> linarith only [hl,hu]

theorem lower_bound (m : Motion n) (ht : 0 < T) :
    ((n:ℝ)-1)*lower (m.X T) ≤ T := by
  have hn : (4:ℝ) ≤ n := by exact_mod_cast m.degree
  have hp : (0:ℝ) < n-1 := by linarith
  have hu := (center_bounds m ht 0).2
  rw [pairCenter,sub_zero,foot,one_div,inv_mul_eq_div,le_div_iff₀ hp] at hu
  unfold lower
  linarith only [hu]

end RayCount

end
end HeatKernel.FirstFoot
