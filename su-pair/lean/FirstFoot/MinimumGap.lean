/-
An all-time lower bound for the minimum gap and a local pressure comparison.
-/
import FirstFoot.GapImpulse

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {i : ℤ}
variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3)

theorem small_deriv (h : ℕ) (ht : 0 < T) :
    HasDerivAt (fun t => smallGap h (m.X t)) (smallGap h (m.v T)) T := by
  simp_rw [smallGap_eq]
  exact (m.velocity (h+1) T ht).fun_sub (m.velocity h T ht)

include hh

theorem minimum_gap (ht : 0 < T) :
    8*T/n ≤ 3*smallGap h (m.X T)+sinh (smallGap h (m.X T)) := by
  let d := fun t => smallGap h (m.X t)
  let f := fun t => 3*d t+sinh (d t)
  let v := fun t => (3+cosh (d t))*smallGap h (m.v t)
  have hc : ContinuousOn d (Set.Icc 0 T) :=
    ((m.cont ((h:ℤ)+1)).sub (m.cont (((h:ℤ)+1)-1))).mono Set.Icc_subset_Ici_self
  have hf : ContinuousOn f (Set.Icc 0 T) :=
    (continuousOn_const.mul hc).add (continuous_sinh.comp_continuousOn hc)
  have hv (t) (hu : t ∈ Set.Ioo 0 T) : HasDerivAt f (v t) t := by
    have hd := m.small_deriv h hu.1
    apply ((hd.const_mul 3).fun_add hd.sinh).congr_deriv
    dsimp [v,d]
    ring
  obtain ⟨t,hu,he⟩ := exists_hasDerivAt_eq_slope f v ht hf hv
  have h₀ : f 0 = 0 := by simp [f,d,smallGap_eq,m.zero]
  have h₁ : 8/n ≤ v t := m.small_rate hh hu.1
  rw [he, h₀, sub_zero, sub_zero, le_div_iff₀ ht] at h₁
  rw [div_mul_eq_mul_div] at h₁
  exact h₁

theorem local_pressure (ht : 0 < T) (i j : ℤ) :
    pressure (spacing (m.X T) i)-pressure (spacing (m.X T) j) ≤ 1/8 := by
  have hr := m.row T ht
  apply le_trans _ (m.pressure_spread hh ht)
  exact sub_le_sub (Pressure.anti (hr.spacing_pos _) (hr.spacing_pos _)
    (m.gap_range hh ht i).1) (Pressure.anti (hr.spacing_pos _) (hr.spacing_pos _)
    (m.gap_range hh ht j).2)

theorem span_rate (ht : 0 < T) (hi : 0 ≤ i) (hi' : i ≤ h) :
    8*pressure (smallGap h (m.X T))*
    (1-n*averageGap (m.v T) i (h+1)/2) ≤ 1 := by
  have H := m.future_bound hh ht hi hi'
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact H.relative hn (m.large_speed ht) (m.left_remaining hh ht)
    ((m.row T ht).spacing_pos _) (m.pressure_spread hh ht) (m.avg_range hh ht (by omega)).2

end Motion

end
end HeatKernel.FirstFoot
