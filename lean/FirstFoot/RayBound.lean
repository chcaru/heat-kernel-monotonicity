/-
Transfer the exact signed mass to the kernel and to every increment of the kernel.
-/
import FirstFoot.RayLeft
import FirstFoot.RayMass
import FirstFoot.SlideHalf

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open MeasureTheory Contour
open Circle hiding lower
open scoped Interval

variable {n p : ℕ} {T t s : ℝ} (m : Motion n (p+1))

theorem mass_transfer (ht : 0 < T) {g : ℝ → ℝ}
    (hg : AntitoneOn g (Set.Icc 0 T)) (hp : 0 ≤ g T)
    (hi : IntegrableOn (fun y => g y * count (m.localX T) 0 (m.leftEnd T) y) (Set.Ioc 0 T)) :
    (∫ y in Set.Ioc 0 T, g y * count (m.localX T) 0 (m.leftEnd T) y) ≤ g T * -m.gain T := by
  let f := count (m.localX T) 0 (m.leftEnd T)
  obtain ⟨r,hr,hs⟩ := Count.cut (m.local_row ht).toOrderedLift
    (m.local_fold ht le_rfl (by decide)) ht (m.leftEnd T)
  obtain ⟨hf,hu⟩ := exact_half_int m ht
  have he : ∀ᵐ y ∂volume.restrict (Set.Ioc 0 T), g y * f y ≤ g r * f y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hm : y ∈ Set.Icc 0 T := ⟨hy.1.le,hy.2⟩
    rcases lt_trichotomy (f y) 0 with hh|hh|hh
    · exact mul_le_mul_of_nonpos_right (hg hm hr ((hs y hm).1 hh)) hh.le
    · simp [hh]
    exact mul_le_mul_of_nonneg_right (hg hr hm ((hs y hm).2 hh)) hh.le
  have ha := integral_mono_ae hi (hf.const_mul (g r)) he
  rw [integral_const_mul] at ha
  have hb := hg hr (Set.right_mem_Icc.mpr ht.le) hr.2
  exact ha.trans ((mul_le_mul_of_nonneg_left hu.le (hp.trans hb)).trans
    (mul_le_mul_of_nonpos_right hb (neg_nonpos.mpr (m.gain_pos ht).le)))

theorem margin (ht : 0 < T) (ha : t ∈ Heights) :
    K T (cos t) T * (m.gain T) / 2 ≤
      -(phase (m.localX T) (m.leftEnd T) t + t/2) / sin t := by
  have hc := valid_cos (Set.Ioo_subset_Ico_self ha)
  obtain ⟨hi,he⟩ := phase_int (m.local_row ht).toOrderedLift ht (m.leftEnd T) ha
  have hu := mass_transfer m ht (hc.strict ht).antitoneOn (hc.Kpos ht _).le hi
  rw [he] at hu
  rw [neg_div]
  linarith only [hu]

theorem increment (ht : 0 < T) (hs : s ∈ Heights) (ha : t ∈ Heights) (hst : s ≤ t) :
    (K T (cos t) T - K T (cos s) T)*(m.gain T)/2 ≤
      -(phase (m.localX T) (m.leftEnd T) t + t/2) / sin t -
      -(phase (m.localX T) (m.leftEnd T) s + s/2) / sin s := by
  have hp := valid_cos (Set.Ioo_subset_Ico_self ha)
  have hq := valid_cos (Set.Ioo_subset_Ico_self hs)
  have hm := cos_le_cos_of_nonneg_of_le_pi hs.1.le ha.2.le hst
  obtain ⟨hi,he⟩ := phase_int (m.local_row ht).toOrderedLift ht (m.leftEnd T) ha
  obtain ⟨hj,hf⟩ := phase_int (m.local_row ht).toOrderedLift ht (m.leftEnd T) hs
  have hu := mass_transfer m ht (diff_anti ht hp hq hm) (diff_pos ht hp hq hm T)
    (by simp only [sub_mul]; exact hi.sub hj)
  simp only [sub_mul,integral_sub hi hj,he,hf] at hu
  rw [neg_div,neg_div]
  linarith only [hu]

theorem left_side (ht : 0 < T) :
    WeakCost (fun t => -(phase (m.localX T) (m.leftEnd T) t + t/2)) := by
  have hu := m.gain_pos ht
  constructor
  · intro t ha
    have hp := valid_cos (Set.Ioo_subset_Ico_self ha)
    have hb := (half_pos (mul_pos (hp.Kpos ht T) hu)).trans_le (margin m ht ha)
    rw [lt_div_iff₀ (sin_pos_of_pos_of_lt_pi ha.1 ha.2),zero_mul] at hb
    exact hb.le
  intro s hs t ha hst
  have hd := diff_pos ht (valid_cos (Set.Ioo_subset_Ico_self ha))
    (valid_cos (Set.Ioo_subset_Ico_self hs)) (cos_le_cos_of_nonneg_of_le_pi hs.1.le ha.2.le hst) T
  exact sub_nonneg.mp ((div_nonneg (mul_nonneg hd hu.le) (by norm_num)).trans (increment m ht hs ha hst))

end RayCount

end
end HeatKernel.FirstFoot
