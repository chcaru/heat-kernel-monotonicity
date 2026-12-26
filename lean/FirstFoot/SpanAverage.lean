/-
Bounds for every average spacing, including each single gap.
-/
import FirstFoot.LeftImpulse
import FirstFoot.PressureRates

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {i : ℤ}
variable {j : ℤ}

def averageGap (X : ℤ → ℝ) (i j : ℤ) := (X j-X i)/((j:ℝ)-i)

theorem avg_one (X : ℤ → ℝ) (i : ℤ) : averageGap X i (i+1) = spacing X (i+1) := by
  simp [averageGap,spacing]

theorem avg_small (h : ℕ) (X : ℤ → ℝ) : averageGap X h (h+1) = smallGap h X :=
  avg_one X h

theorem avg_large (X : ℤ → ℝ) : averageGap X (-1) 0 = largeGap X := by
  simp [averageGap,largeGap,spacing]

theorem avg_pos (ht : 0 < T) (hij : i < j) :
    0 < averageGap (m.X T) i j :=
  div_pos (sub_pos.mpr ((m.row T ht).strict hij)) (sub_pos.mpr (by exact_mod_cast hij))

theorem avg_initial (hij : i < j) : averageGap (m.v 0) i j = 2/n := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := m.degree; omega)
  have h₀ : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  rw [averageGap,m.initial,m.initial,baseSpeed,baseSpeed]
  field_simp
  ring

theorem small_spacing (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (ht : 0 < T) :
    Separated (m.X T) (smallGap h (m.X T)) := by
  refine separated_of_steps fun i => ?_
  simpa only [spacing,add_sub_cancel_right] using (m.gap_range hh ht (i+1)).1

theorem large_spacing (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (ht : 0 < T)
    (hij : i ≤ j) : m.X T j-m.X T i ≤ ((j:ℝ)-i)*largeGap (m.X T) := by
  have hs : Separated (fun k => -m.X T k) (-largeGap (m.X T)) := by
    refine separated_of_steps fun k => ?_
    have hl := (m.gap_range hh ht (k+1)).2
    rw [spacing,add_sub_cancel_right] at hl
    linarith only [hl]
  linarith only [hs i j hij]

theorem avg_range (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (ht : 0 < T)
    (hij : i < j) :
    smallGap h (m.X T) ≤ averageGap (m.X T) i j ∧
    averageGap (m.X T) i j ≤ largeGap (m.X T) := by
  have h₀ : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  rw [averageGap, le_div_iff₀ h₀, div_le_iff₀ h₀]
  constructor <;> rw [mul_comm]
  · exact m.small_spacing hh ht i j hij.le
  · linarith only [m.large_spacing hh ht hij.le]

theorem large_speed (ht : 0 < T) : 2/n ≤ largeGap (m.v T) := by
  have hn := m.degree
  have ha := m.left_velocity (i := 0) le_rfl (by omega) Set.self_mem_Ici ht.le ht.le
  have hb := m.right_velocity (i := -1) (.inr rfl) Set.self_mem_Ici ht.le ht.le
  rw [← m.avg_initial (by decide : (-1:ℤ) < 0), avg_large,
    largeGap_eq, largeGap_eq]
  exact sub_le_sub ha hb

end Motion

end
end HeatKernel.FirstFoot
