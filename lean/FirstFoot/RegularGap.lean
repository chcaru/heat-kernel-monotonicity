/-
Uniform bound for the regular term at every label of a period.
-/
import FirstFoot.BoseMajorant
import FirstFoot.VelocityCap

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {i : ℤ}
variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3)
include hh

theorem neighbor_bounds (ht : 0 < T) (i : ℤ) (k : ℕ) :
    bose (((k:ℝ)+1)*largeGap (m.X T)) ≤
        signedBose (m.X T (i+↑(k+1:ℕ))-m.X T i) ∧
      signedBose (m.X T (i+↑(k+1:ℕ))-m.X T i) ≤
        bose (((k:ℝ)+1)*smallGap h (m.X T)) := by
  have hij : i < i+↑(k+1:ℕ) := by omega
  have hr := m.row T ht
  have hp := sub_pos.mpr (hr.strict hij)
  have h₁ := m.small_spacing hh ht i _ hij.le
  have h₂ := m.large_spacing hh ht hij.le
  rw [signedBose_pos hp]
  push_cast at h₁ h₂ hp ⊢
  have hs : 0 < smallGap h (m.X T) := hr.spacing_pos _
  have hl : 0 < largeGap (m.X T) := hr.spacing_pos _
  exact ⟨bose_anti hp (mul_pos (by positivity : 0 < (k:ℝ)+1) hl) (by linarith only [h₂]),
    bose_anti (mul_pos (by positivity : 0 < (k:ℝ)+1) hs) hp (by linarith only [h₁])⟩

theorem side_bose (ht : 0 < T) (i : ℤ) (k : ℕ) :
    |sideDiff signedBose (m.X T) i (k+1)| ≤
    Pressure.major (smallGap h (m.X T)) k - Pressure.major (largeGap (m.X T)) k := by
  have h₁ := m.neighbor_bounds hh ht i k
  have h₂ := m.neighbor_bounds hh ht (i-↑(k+1:ℕ)) k
  rw [sub_add_cancel] at h₂
  have hs : 0 < smallGap h (m.X T) := (m.row T ht).spacing_pos _
  have hl : smallGap h (m.X T) ≤ largeGap (m.X T) := (m.gap_range hh ht 0).1
  apply le_trans _ (Pressure.major_difference hs hl k)
  unfold sideDiff
  exact abs_sub_le_iff.mpr ⟨sub_le_sub h₁.2 h₂.1,sub_le_sub h₂.2 h₁.1⟩

theorem correction_spread (ht : 0 < T) {g : ℤ → ℝ}
    (hg : Field signedBose (m.X T) (correction g)) (i : ℤ) :
    |correction g i| ≤ pressure (smallGap h (m.X T))-pressure (largeGap (m.X T)) := by
  have hp := hg.paired boseInteraction i
  have h₁ := (hasSum_nat_add_iff' 1).mpr hp
  rw [sum_range_one,show sideDiff signedBose (m.X T) i 0 = 0 by simp [sideDiff],
    sub_zero] at h₁
  have hs : 0 < smallGap h (m.X T) := (m.row T ht).spacing_pos _
  have hl : 0 < largeGap (m.X T) := (m.row T ht).spacing_pos _
  have h₂ := (Pressure.major_total hs).sub (Pressure.major_total hl)
  rw [abs_le]
  constructor
  · exact hasSum_le (fun k => (abs_le.mp (m.side_bose hh ht i k)).1) h₂.neg h₁
  · exact hasSum_le (fun k => (abs_le.mp (m.side_bose hh ht i k)).2) h₁ h₂

theorem correction_eighth (ht : 0 < T) {g : ℤ → ℝ}
    (hg : Field signedBose (m.X T) (correction g)) (i : ℤ) :
    |correction g i| ≤ 1/8 :=
  (m.correction_spread hh ht hg i).trans (m.pressure_spread hh ht)

end Motion

end
end HeatKernel.FirstFoot
