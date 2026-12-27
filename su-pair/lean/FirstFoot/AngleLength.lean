/-
Compare the final angles of the columns to their initial ones after
removing a common time-dependent phase. No integration in singular
angle coordinates is needed.
-/
import FirstFoot.CurveLength

open Matrix Real Finset Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {g : ℝ → Mat n} {L R ρ : ℝ}

theorem continuous_angles (hc : ContinuousEntries g) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (a : Fin n → ℝ) (ρ : ℝ) :
    ContinuousOn (fun r => angles a ρ (rotate (f r) (g r))) (Icc 0 1) := by
  apply continuousOn_finsetSum
  intro j _
  have ht : ContinuousOn (fun r => turn (-f r)) (Icc 0 1) := by
    unfold turn
    fun_prop
  have he : ContinuousOn (fun r => (rotate (f r) (g r) j j).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (ht.mul (hc j j))
  exact continuousOn_const.mul
    (Real.continuous_arccos.comp_continuousOn (continuousOn_const.mul he))

theorem HasLength.weighted (h : HasLength g L) (hr : L < R) (a : Fin n → ℝ) (c : ℝ)
    (hp : 0 < ρ) (hu : ρ < 1) :
    angles a ρ (rotate c (g 1)) - angles a ρ (rotate 0 (g 0)) ≤
      √((∑ j, a j^2) * (R^2 + n*c^2)) := by
  obtain ⟨S,q,hc,h0,h1,hd⟩ := h.clock hr
  let A := ∑ j, a j^2
  let B := √(A * (R^2 + n*c^2))
  let F := fun r => B*q r - angles a ρ (rotate (c*q r) (g r))
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hF : ContinuousOn F (Icc 0 1) := (continuousOn_const.mul hc).sub
    (continuous_angles h.2.1 (continuousOn_const.mul hc) a ρ)
  have hle : F 0 ≤ F 1 := by
    refine through_corners S zero_le_one hF ?_
    intro s hs hS
    obtain ⟨V,v,hV,hv,hp',hl⟩ := hd s hs hS
    have hsu : ∀ᶠ r in 𝓝 s, g r ∈ specialUnitaryGroup (Fin n) ℂ := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hh
      exact h.1 r (Ioo_subset_Icc_self hh)
    obtain ⟨w,hw,hb⟩ := hV.shift_bound hsu (hv.const_mul c) a hp hu
    refine ⟨_,(hv.const_mul B).sub hw,sub_nonneg.mpr ?_⟩
    have hsq : w^2 ≤ (B*v)^2 := by
      rw [mul_pow,show B^2 = A * (R^2 + n*c^2) from Real.sq_sqrt (by positivity)]
      refine hb.trans ?_
      change A * _ ≤ _
      rw [mul_assoc A]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hl]) hA
    exact le_of_sq_le_sq hsq (mul_nonneg (sqrt_nonneg _) hp')
  simp only [F,h0,h1,mul_zero,mul_one,zero_sub] at hle
  change _ ≤ B
  linarith only [hle]

theorem HasLength.angle_bound (h : HasLength g L) (hr : L < R) (a : Fin n → ℝ) (c : ℝ) :
    angles a 1 (rotate c (g 1)) - angles a 1 (rotate 0 (g 0)) ≤
      √((∑ j, a j^2) * (R^2 + n*c^2)) := by
  have hc : Continuous (fun r => angles a r (rotate c (g 1)) -
      angles a r (rotate 0 (g 0))) := by
    unfold angles
    fun_prop
  refine le_of_tendsto ((hc.tendsto 1).mono_left
    (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr'
  exact h.weighted hr a c hr'.1 hr'.2

end
end HeatKernel.FirstFoot.Turns
