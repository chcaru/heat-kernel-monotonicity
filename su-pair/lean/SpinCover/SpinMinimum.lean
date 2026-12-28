/-
Maximum principle on the compact group for the finite-dimensional heat flows.
-/
import SpinCover.SpinTime

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

open Set

theorem second_min {f u : ℝ → ℝ} {d : ℝ} (h : ∀ s, HasDerivAt f (u s) s)
    (hd : HasDerivAt u d 0) (hm : ∀ s, f 0 ≤ f s) : 0 ≤ d := by
  have hz : u 0 = 0 :=
    (show IsLocalMin f 0 from Eventually.of_forall hm).hasDerivAt_eq_zero (h 0)
  by_contra! hneg
  have ht := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds hneg)
  obtain ⟨b,hb,hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f u hb
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  have hh : slope u 0 c < 0 := hlt hc
  rw [slope_def_field,hz,sub_zero,he] at hh
  exact hh.not_ge (div_nonneg (div_nonneg (sub_nonneg.mpr (hm b)) (sub_nonneg.mpr
    (le_of_lt (show 0 < b from hb)))) (sub_nonneg.mpr hc.1.le))

theorem left_min {f : ℝ → ℝ} {d s : ℝ} (h : HasDerivAt f d s)
    (hs : 0 < s) (hm : ∀ t ∈ Icc 0 s, f s ≤ f t) : d ≤ 0 := by
  apply le_of_tendsto (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm t (Ioo_subset_Icc_self ht)))
    (sub_nonpos.mpr ht.2.le)

theorem lap_min (a : Frame n) {m : ℕ} {f : Space n} (hf : f ∈ tower n m)
    (g : GroupEl n) (hm : ∀ x, f g ≤ f x) : 0 ≤ a.lap f g := by
  rw [Frame.lap,ContinuousMap.sum_apply]
  apply sum_nonneg
  intro i _
  apply second_min (tower_field hf (a.V i) g) ((tower_field (field_mem hf _) _).at_zero g)
  intro s
  rw [move_zero,mul_one]
  exact hm _

theorem Flow.positive {a : Frame n} {m : ℕ} {u : ℝ → Space n} (h : Flow a m u)
    (h0 : ∀ g, 0 ≤ u 0 g) {t : ℝ} (ht : 0 ≤ t) (x : GroupEl n) : 0 ≤ u t x := by
  by_contra! hx
  let c := -u t x / (t+1)
  have hc : 0 < c := div_pos (neg_pos.mpr hx) (by linarith)
  have hu : u t x + c*t < 0 := by
    have hh : c * (t+1) = -u t x := div_mul_cancel₀ _ (by linarith)
    linarith
  let F (p : ℝ × GroupEl n) := u p.1 p.2 + c * p.1
  have hf : Continuous F := h.joint.add (continuous_const.mul continuous_fst)
  have he : (t,x) ∈ Icc 0 t ×ˢ (univ : Set (GroupEl n)) :=
    ⟨right_mem_Icc.mpr ht,mem_univ _⟩
  obtain ⟨⟨s,g⟩,hs,hg⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨_,he⟩ hf.continuousOn
  have hs' : s ∈ Icc 0 t := hs.1
  have hs0 : 0 < s := by
    apply lt_of_le_of_ne hs'.1
    intro heq
    subst s
    have hm : u 0 g + c*0 ≤ u t x + c*t := hg he
    linarith [h0 g]
  have hl := lap_min a (h.mem s) g (fun y => le_of_add_le_add_right
    (show u s g + c*s ≤ u s y + c*s from @hg (s,y) ⟨hs',mem_univ _⟩))
  have hd := left_min ((h.time s g).add ((hasDerivAt_id' s).const_mul c)) hs0
    (fun r hr => @hg (r,g) ⟨⟨hr.1,hr.2.trans hs'.2⟩,mem_univ _⟩)
  linarith
end
end HeatKernel.Spin
