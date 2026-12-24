/-
In degree four the two interior sites have oppositely signed
accelerations. The shorter interval therefore increases. This gives
the stiffness bound up to the first hitting time.
-/
import FirstFoot.Ordered
import FirstFoot.Stopping

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable (m : Motion 4) {T : ℝ}

theorem inner_accel (hT : 0 < T) :
    force (spanGap 4 (m.X T)) - force (gap (m.X T)) ≤ m.F T 1 := by
  have hr := m.row T hT
  have ho := m.folded (a := 2) (by decide) (by decide) hT
  have hs := (m.law T hT).center 2 1
  have hp (k : ℤ) : 0 ≤ pull (m.X T) 2 1 k := by
    have h := ho.ordered (i := 1) (j := max (k%((4:ℕ):ℤ)) (2-k%((4:ℕ):ℤ)))
      (by decide) (by omega) (by omega)
    rw [center_inner, hr.center_mod 2 k] at h
    exact hr.pull_nonneg h
  have h := hs.summable.sum_le_tsum {0,2} (fun k _ => hp k)
  rw [hs.tsum_eq, sum_pair (by decide : (0:ℤ) ≠ 2), pull_eq, pull_eq] at h
  norm_num [pairCenter] at h
  rw [show m.X T 0-m.X T 1 = -(m.X T 1-m.X T 0) by ring, force_neg] at h
  norm_num [spanGap,gap]
  linarith

theorem outer_accel (hT : 0 < T) : m.F T 2 ≤ 0 := by
  have hr := m.row T hT
  have ho := m.folded (a := 0) (by decide) (by decide) hT
  have hs := (m.law T hT).center 0 2
  have hp (k : ℤ) : pull (m.X T) 0 2 k ≤ 0 := by
    have h := ho.ordered (i := min (k%((4:ℕ):ℤ)) (0+((4:ℕ):ℤ)-k%((4:ℕ):ℤ))) (j := 2)
      (by omega) (by decide) (by omega)
    rw [hr.center_min, hr.center_mod 0 k] at h
    exact hr.pull_nonpos h
  have h := hasSum_le hp hs hasSum_zero
  have hv := (m.field T hT).periodic hr (-2)
  norm_num [pairCenter] at h hv
  linarith

theorem inner_stiffness (hT : 0 < T) :
    stiffness (gap (m.X T)) * (gap (m.X T)-spanGap 4 (m.X T)) ≤ m.F T 1 :=
  (force_difference (m.four_bounds hT).pos (m.four_bounds hT).le).trans (m.inner_accel hT)

theorem inner_nonneg (hT : 0 < T) : 0 ≤ m.F T 1 :=
  (mul_nonneg (stiffness_pos (m.row T hT).gap_pos).le
    (sub_nonneg.mpr (m.four_bounds hT).le)).trans (m.inner_stiffness hT)

theorem span_increasing :
    MonotoneOn (fun t => spanGap 4 (m.X t)) (Set.Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => spanGap 4 (m.v t))
    (convex_Ici _) ((m.cont (((4:ℕ):ℤ)-2)).sub (m.cont 1)) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (m.dspan t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    apply terminal_slope (x := fun s => spanGap 4 (m.X s))
      (v := fun s => spanGap 4 (m.v s)) (f := fun s => spanGap 4 (m.F s))
      ht m.span_drift m.dspan
      (fun s hs => (m.accel (((4:ℕ):ℤ)-2) s hs).fun_sub (m.accel 1 s hs))
    intro s hs
    norm_num [spanGap]
    exact (m.outer_accel hs).trans (m.inner_nonneg hs)

theorem u_one_mono : MonotoneOn (fun t => m.u t 1) (Set.Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => m.F t 1)
    (convex_Ici _) (m.u_cont 1) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (m.du 1 t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact m.inner_nonneg ht

theorem u_three (hT : 0 < T) : m.u T 3 ≤ 0 := by
  have hv := m.velocity_sum hT (Ico 0 3) 1 fun t ht =>
    (m.field t ht).block forceInteraction (m.row t ht) (by decide) (by decide)
      ((m.ordered t ht).upper 0 3 rfl (by decide))
  have h0 := m.u_total hT
  rw [← range_eq_Ico] at hv
  norm_num [sum_range_succ] at hv h0
  linarith

theorem dw_le (hT : 0 < T) :
    gap (m.v T)-spanGap 4 (m.v T) ≤ 3*m.u T 1 := by
  have h0 := m.u_total hT
  have h3 := m.u_three hT
  norm_num [sum_range_succ, u, baseSpeed, foot, gap, spanGap] at h0 h3 ⊢
  linarith

theorem first_hit (hT : 0 < T) :
    stiffness (gap (m.X T)) * (gap (m.X T)-spanGap 4 (m.X T))^2 ≤ 3*(m.u T 1)^2 := by
  refine first_hit_square (w := fun t => gap (m.X t)-spanGap 4 (m.X t))
    (u := fun t => m.u t 1) (w' := fun t => gap (m.v t)-spanGap 4 (m.v t))
    (u' := fun t => m.F t 1) hT (stiffness_pos (m.row T hT).gap_pos).le
    (((m.cont 1).sub (m.cont 0)).sub ((m.cont (((4:ℕ):ℤ)-2)).sub (m.cont 1)))
    (m.u_cont 1) (by simp [gap, spanGap, m.zero]) (m.u_zero 1)
    (fun t ht => (m.dgap t ht).fun_sub (m.dspan t ht)) (m.du 1)
    (fun _ ht => sub_nonneg.mpr (m.four_bounds ht).le) m.u_one_mono
    (fun _ ht => m.dw_le ht) ?_
  intro t ht hw
  have hl : gap (m.X t) ≤ gap (m.X T) := by
    have hx : spanGap 4 (m.X t) ≤ spanGap 4 (m.X T) :=
      m.span_increasing ht.1.le hT.le ht.2.le
    linarith
  exact (mul_le_mul_of_nonneg_right
    (stiffness_anti (m.row t ht.1).gap_pos (m.row T hT).gap_pos hl)
    (sub_nonneg.mpr (m.four_bounds ht.1).le)).trans (m.inner_stiffness ht.1)

theorem residual_inner {g : ℤ → ℝ} (hT : 0 < T)
    (hg : Field signedBose (m.X T) (correction g)) :
    √(stiffness (gap (m.X T)) / 12) * (gap (m.X T) - spanGap 4 (m.X T)) ≤
      m.residual T g 1 := by
  have h := hg.block boseInteraction (m.row T hT) (by decide) (by decide)
    ((m.ordered T hT).upper 1 2 rfl (by decide))
  norm_num [sum_Ico_eq_sum_range, sum_range_succ] at h
  have hu : 0 ≤ m.u T 1 := by
    simpa only [m.u_zero] using m.u_one_mono Set.self_mem_Ici hT.le hT.le
  have hk := stiffness_pos (m.row T hT).gap_pos
  have he := m.first_hit hT
  apply le_trans (b := m.u T 1 / 2)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith
  · norm_num [residual]
    linarith

end Motion

end
end HeatKernel.FirstFoot
