/-
Tangent comparisons at a fixed time in the forward direction.
-/
import FirstFoot.SpanAverage

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {i : ℤ}
variable {t : ℝ}

theorem site_chord (i : ℤ) (ht : 0 < T) (hu : T ≤ t) :
    ∃ y ∈ Set.Icc T t, m.X t i = m.X T i + (t-T)*m.v y i := by
  rcases hu.eq_or_lt with rfl|h
  · exact ⟨_, Set.left_mem_Icc.mpr le_rfl, by ring⟩
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (fun w => m.X w i)
    (fun w => m.v w i) h ((m.cont i).mono fun _ hw => ht.le.trans hw.1)
    (fun w hw => m.velocity i w (ht.trans hw.1))
  refine ⟨y, ⟨hy.1.le,hy.2.le⟩, ?_⟩
  linarith only [(eq_div_iff (sub_pos.mpr h).ne').mp he]

theorem left_tangent (ht : 0 < T) (hu : T ≤ t) (hi : 0 ≤ i) (hi' : 2*i ≤ n-2) :
    m.X T i+(t-T)*m.v T i ≤ m.X t i := by
  obtain ⟨y,hy,he⟩ := m.site_chord i ht hu
  rw [he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (m.left_velocity hi hi' ht.le (ht.le.trans hy.1) hy.1) (sub_nonneg.mpr hu))

theorem right_tangent (ht : 0 < T) (hu : T ≤ t)
    (hi : ((n:ℤ)-1 ≤ 2*i ∧ i < n) ∨ i = -1) :
    m.X t i ≤ m.X T i+(t-T)*m.v T i := by
  obtain ⟨y,hy,he⟩ := m.site_chord i ht hu
  rw [he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (m.right_velocity hi ht.le (ht.le.trans hy.1) hy.1) (sub_nonneg.mpr hu))

theorem large_tangent (ht : 0 < T) (hu : T ≤ t) :
    Pressure.ray T (largeGap (m.X T)) (largeGap (m.v T)) t ≤ largeGap (m.X t) := by
  have hn := m.degree
  simp only [Pressure.ray,largeGap_eq]
  linarith only [m.left_tangent ht hu (i := 0) le_rfl (by omega),
    m.right_tangent ht hu (i := -1) (.inr rfl)]

theorem avg_tangent (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (ht : 0 < T) (hu : T ≤ t)
    (hi : 0 ≤ i) (hi' : i ≤ h) :
    smallGap h (m.X t) ≤ Pressure.ray T (averageGap (m.X T) i (h+1))
      (averageGap (m.v T) i (h+1)) t := by
  have hij : i < (h:ℤ)+1 := by omega
  have h₀ : 0 < ((↑h+1:ℤ):ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  apply (m.avg_range hh (ht.trans_le hu) hij).1.trans
  unfold Pressure.ray averageGap
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ h₀.le
  linarith only [m.left_tangent ht hu hi (by omega),
    m.right_tangent ht hu (i := h+1) (.inl ⟨by omega,by omega⟩)]

end Motion

end
end HeatKernel.FirstFoot
