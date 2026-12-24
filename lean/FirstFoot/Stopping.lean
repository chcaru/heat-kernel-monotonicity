/-
Two real-variable arguments used for the velocity estimates. A first
hitting time removes the need to assume a global ordering of velocities.
-/
import FirstFoot.Barrier

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

theorem terminal_slope {x v f : ℝ → ℝ} {a T : ℝ}
    (ht : 0 < T) (hlim : Tendsto (fun t => x t/t) atTop (𝓝 a))
    (hv : ∀ t, 0 < t → HasDerivAt x (v t) t)
    (hf : ∀ t, 0 < t → HasDerivAt v (f t) t)
    (hs : ∀ t, 0 < t → f t ≤ 0) : a ≤ v T := by
  have ha : AntitoneOn v (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := f) (convex_Ioi _)
      (fun t h => (hf t h).continuousAt.continuousWithinAt)
      (fun t h => (hf t (interior_subset h)).hasDerivWithinAt)
      (fun t h => hs t (interior_subset h))
  have h0 : Tendsto (fun t : ℝ => (x T-v T*T)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun t => v T+(x T-v T*T)/t) atTop (𝓝 (v T)) := by
    simpa using h0.const_add (v T)
  refine le_of_tendsto_of_tendsto hlim h1 ?_
  filter_upwards [eventually_gt_atTop T] with t h
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope x v h
    (fun y hy => (hv y (ht.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hv y (ht.trans hy.1))
  have hp := ha ht (ht.trans hz.1) hz.1.le
  rw [he, div_le_iff₀ (sub_pos.mpr h)] at hp
  have hpos := ht.trans h
  field_simp
  linarith

/-- Stop at the first time w reaches the desired value. Before that
time we only need a force bound on the sublevel set w(t) ≤ w(T). -/
theorem first_hit_square {w u w' u' : ℝ → ℝ} {T k : ℝ}
    (hT : 0 < T) (hk : 0 ≤ k)
    (hw : ContinuousOn w (Ici 0)) (hu : ContinuousOn u (Ici 0))
    (hw0 : w 0 = 0) (hu0 : u 0 = 0)
    (hdw : ∀ t, 0 < t → HasDerivAt w (w' t) t)
    (hdu : ∀ t, 0 < t → HasDerivAt u (u' t) t)
    (hwpos : ∀ t, 0 < t → 0 ≤ w t) (hum : MonotoneOn u (Ici 0))
    (hww : ∀ t, 0 < t → w' t ≤ 3*u t)
    (huu : ∀ t ∈ Ioo 0 T, w t ≤ w T → k*w t ≤ u' t) :
    k * w T ^ 2 ≤ 3 * u T ^ 2 := by
  rcases (hwpos T hT).eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  let A := {t : ℝ | t ∈ Icc 0 T ∧ w T ≤ w t}
  have ha : IsClosed A :=
    isClosed_Icc.isClosed_le continuousOn_const (hw.mono Icc_subset_Ici_self)
  have hc : IsCompact A := isCompact_Icc.of_isClosed_subset ha (fun _ ht => ht.1)
  obtain ⟨r,hr⟩ := hc.exists_isLeast ⟨T, right_mem_Icc.mpr hT.le, le_rfl⟩
  obtain ⟨⟨hr0, hrT⟩, he⟩ := hr.1
  have hr' : 0 < r := by
    refine lt_of_le_of_ne hr0 ?_
    intro hz
    rw [← hz, hw0] at he
    exact h.not_ge he
  have hup (t : ℝ) (ht : 0 < t) : 0 ≤ u t := by
    simpa only [hu0] using hum self_mem_Ici ht.le ht.le
  have hstop : k * w r ^ 2 ≤ 3 * u r ^ 2 := by
    refine velocity_square (w' := w') (u' := u') hr' hk
      (hw.mono Icc_subset_Ici_self) (hu.mono Icc_subset_Ici_self) hw0 hu0
      (fun t ht => hdw t ht.1) (fun t ht => hdu t ht.1) (fun t ht => hwpos t ht.1)
      (fun t ht => hup t ht.1) (fun t ht => hww t ht.1) ?_
    intro t ht
    have htr := ht.2.trans_le hrT
    refine huu t ⟨ht.1,htr⟩ (le_of_not_ge ?_)
    intro ht'
    exact ht.2.not_ge (hr.2 (show t ∈ A from ⟨⟨ht.1.le,htr.le⟩,ht'⟩))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le he 2) hk).trans
    (hstop.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hup r hr') (hum hr0 hT.le hrT) 2) (by norm_num)))

end
end HeatKernel.FirstFoot
