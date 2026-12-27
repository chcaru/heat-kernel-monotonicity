/-
An interior equality in a folded row forces all centers on that axis to coincide.
-/
import FirstFoot.ContactForce
import FirstFoot.AxisStrict

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n : ℕ} {a i j : ℤ} {T : ℝ}

theorem Trajectory.constant_of_tie (M : Trajectory n)
    (hr : ∀ t, 0 < t → Folded n (M.X t) a) (ht : 0 < T)
    (hi : i ∈ representatives n a) (hj : j ∈ representatives n a) (hij : i < j)
    (he : pairCenter (M.X T) a i = pairCenter (M.X T) a j) (k : ℤ) :
    pairCenter (M.X T) a k = pairCenter (M.X T) a i := by
  by_contra hk
  have hc : Reversal n (M.X T) a i j :=
    ⟨hi,hj,hij,he.le,fun l hl h => he.le.trans (hr T ht hl hj h),
      fun l hl h => (hr T ht hi hl h).trans he.le⟩
  have hf := hc.strict_force (M.row T ht) (M.law T ht) he hk
  let w := fun t => pairCenter (M.X t) a j - pairCenter (M.X t) a i
  let v := fun t => pairCenter (M.v t) a j - pairCenter (M.v t) a i
  have hm : IsMaxOn w (Set.Icc 0 (T+1)) T := by
    intro t h
    change w t ≤ w T
    unfold w
    rw [he,sub_self,sub_nonpos]
    rcases h.1.eq_or_lt with he'|hp
    · simp [← he',pairCenter,M.zero]
    exact hr t hp hi hj hij.le
  have hh := acceleration_at_max (v := v) ht (by linarith : T < T+1) hm
    (fun t hp => (M.velocity_center a j t hp).fun_sub (M.velocity_center a i t hp))
    ((M.accel_center a j T ht).fun_sub (M.accel_center a i T ht))
  exact (sub_pos.mpr hf).not_ge hh

theorem Motion.strict_fold {edge : ℕ} (m : Motion n edge) (ht : 0 < T)
    (ha : -1 ≤ a) (hu : a ≤ n-2) :
    StrictAntiOn (pairCenter (m.X T) a) ↑(representatives n a) := by
  intro i hi j hj hij
  refine lt_of_le_of_ne (m.folded ha hu ht hi hj hij.le) ?_
  intro he
  have hc := m.trajectory.constant_of_tie (fun t h => m.folded ha hu h) ht hi hj hij he.symm
  have hp := m.fold_span ht ha hu rfl rfl
  change 0 < centerSpan (m.trajectory.X T) a ((a+1)/2) ((a+n)/2) at hp
  rw [centerSpan,hc ((a+1)/2),hc ((a+n)/2),sub_self] at hp
  exact hp.false

end
end HeatKernel.FirstFoot
