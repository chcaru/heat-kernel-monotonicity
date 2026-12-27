/-
Rolle's theorem gives the bottom endpoint after confinement. No estimate for it is needed.
-/
import FirstFoot.ContourExit

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Contour

theorem near_bottom : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Heights :=
  (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((eventually_lt_nhds pi_pos).filter_mono nhdsWithin_le_nhds)

theorem near_ceiling : ∀ᶠ t in 𝓝[<] π, t ∈ Heights :=
  ((eventually_gt_nhds pi_pos).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[<] π, t < π from self_mem_nhdsWithin)

variable {J F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {l r b d : ℝ}

theorem bottom_limit (hd : ∀ z, HasDerivAt J (F z) z)
    (hc : ∀ t ∈ Heights, x t ∈ Ioo l r)
    (he : ∀ t ∈ Heights, height J (x t) t = 0)
    (hz : ∀ u, height J u 0 = 0) (hu : ∀ u : ℝ, (F u).re = 0 → u = (d:ℝ)) :
    Tendsto x (𝓝[>] 0) (𝓝 d) := by
  choose! v hv hq using fun t (ht : t ∈ Heights) => level_real hd ht (hz _) (he t ht)
  have ht : Tendsto v (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (near_bottom.mono fun t h => (hv t h).1.le) (near_bottom.mono fun t h => (hv t h).2.le)
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (near_bottom.mono fun t h => Ioo_subset_Icc_self (hc t h))
  intro u _ h
  obtain ⟨w,hw,hw'⟩ := h.exists_seq_tendsto
  have hlim : Tendsto (fun n => pt (x (w n)) (v (w n))) atTop (𝓝 (pt u 0)) :=
    hw.ofReal.add ((ht.comp hw').ofReal.mul_const _)
  have hf := (Complex.continuous_re.comp (diff_field hd).continuous).continuousAt.tendsto.comp hlim
  have hzero : Tendsto (fun n => (F (pt (x (w n)) (v (w n)))).re) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((hw'.eventually near_bottom).mono fun n hn => (hq _ hn).symm)
  exact hu u (by simpa using tendsto_nhds_unique hf hzero)

/-- The two endpoints and the interior use separate arguments. -/
theorem close (hc : ∀ t ∈ Heights, ContinuousAt x t)
    (hl : Tendsto x (𝓝[>] 0) (𝓝 d)) (hr : Tendsto x (𝓝[<] π) (𝓝 b)) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 π) ∧ y 0 = d ∧ y π = b ∧
    ∀ t ∈ Heights, y t = x t := by
  let y := fun t : ℝ => if t = 0 then d else if t = π then b else x t
  have h0 : y 0 = d := by simp [y]
  have h1 : y π = b := by simp [y,pi_pos.ne']
  have he (t : ℝ) (ht : t ∈ Heights) : y t = x t := by simp [y,ht.1.ne',ht.2.ne]
  refine ⟨y,?_,h0,h1,he⟩
  intro t ht
  rcases ht.1.eq_or_lt with ha|ha
  · subst t
    refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    rw [ContinuousWithinAt,h0]
    exact hl.congr' (near_bottom.mono fun w hw => (he w hw).symm)
  rcases ht.2.eq_or_lt with hb|hb
  · subst t
    refine (continuousWithinAt_Iio_iff_Iic.mp ?_).mono Icc_subset_Iic_self
    rw [ContinuousWithinAt,h1]
    exact hr.congr' (near_ceiling.mono fun w hw => (he w hw).symm)
  have hmem : t ∈ Heights := ⟨ha,hb⟩
  exact ((hc _ hmem).congr (eventually_of_mem (isOpen_Ioo.mem_nhds hmem)
    (fun w hw => (he w hw).symm))).continuousWithinAt

theorem Band.graph (H : Band J F a) (hz : ∀ u, height J u 0 = 0)
    (hu : ∀ u : ℝ, (F u).re = 0 → u = d) (hb : Anchor F a b) (hi : b ∈ Ioo l r)
    (hs : Sides F a l r) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 π) ∧ y 0 = d ∧ y π = b ∧
    (∀ t ∈ Heights, y t ∈ Ioo l r) ∧ Selected J a y := by
  choose! x hx using fun t (ht : t ∈ Heights) => H.find_point ht
  have hi' : ∀ t ∈ Heights, x t ∈ Ioo l r := fun _ ht => H.confined hx hz hb hi hs ht
  have hl := bottom_limit H.deriv hi' (fun _ ht => (hx _ ht).real) hz hu
  obtain ⟨y,hc,h0,h1,he⟩ := close (fun _ ht => H.continuous hx ht) hl (H.top hx hb)
  exact ⟨y,hc,h0,h1,fun t ht => by rw [he _ ht]; exact hi' t ht,
    fun t ht => by rw [he _ ht]; exact hx _ ht⟩

end Contour

end
end HeatKernel.FirstFoot
