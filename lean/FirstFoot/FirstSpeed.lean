/-
Strict velocity and position of the first center. Use the global fold,
separation, and the two distinct terminal speeds of the extreme centers.
-/
import FirstFoot.StrictCenters

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def farLabel (n : ℕ) : ℤ := (1+(n:ℤ))/2

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ}

theorem PeriodRow.first_range (hr : PeriodRow n T X) (hf : Folded n X 1) :
    CenterRange X 1 1 (farLabel n) := by
  intro k
  have hn := hr.degree
  have h0 := Int.emod_nonneg k (show (n:ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos k (show 0 < (n:ℤ) by omega)
  rw [← hr.center_mod 1 k]
  unfold farLabel
  by_cases he : k%n = 0
  · rw [he,show (0:ℤ) = 1-1 by norm_num,center_reflect]
    exact ⟨hf.ordered (by omega) (by omega) (by omega),le_rfl⟩
  rw [← hr.center_min 1 (k%n)]
  exact ⟨hf.ordered (by omega) (by omega) (by omega),
    hf.ordered (by omega) (by omega) (by omega)⟩

namespace Motion

variable (m : Motion n)

theorem first_range (ht : 0 < T) : CenterRange (m.X T) 1 1 (farLabel n) :=
  (m.row T ht).first_range (m.folded (by decide) (by have := m.degree; omega) ht)

theorem first_spread (ht : 0 < T) : 0 < centerSpan (m.X T) 1 1 (farLabel n) := by
  have hn := m.degree
  have hu := m.terminal_center (a := 1) (by decide) (by omega) 1
    (mem_reps.mpr (by omega))
  have hv := m.terminal_center (a := 1) (by decide) (by omega) (farLabel n)
    (mem_reps.mpr (by unfold farLabel; omega))
  have hl : 0 < profile n m.turn.val 1 1-profile n m.turn.val 1 (farLabel n) := by
    have hp := And.intro m.turn.pos (m.turn.half hn)
    have h2 : 2 ≤ farLabel n := by unfold farLabel; omega
    unfold profile
    split_ifs <;> first | omega | linarith [hp.1,hp.2]
  apply m.strict_centers ht (fun _ h => m.first_range h)
  obtain ⟨t,ht',h⟩ := ((eventually_ge_atTop T).and
    ((hu.sub hv).eventually (eventually_gt_nhds hl))).exists
  refine ⟨t,ht',?_⟩
  rw [← sub_div] at h
  rw [lt_div_iff₀ (ht.trans_le ht'),zero_mul] at h
  exact h

theorem first_accel (ht : 0 < T) : 0 < pairCenter (m.F T) 1 1 :=
  (m.first_range ht).strict (m.row T ht) (m.law T ht) (m.first_spread ht)

theorem first_initial : 2*m.turn.val ≤ pairCenter (m.v 0) 1 1 := by
  have hn : (4:ℝ) ≤ n := by exact_mod_cast m.degree
  have hn0 : (0:ℝ) < n := by linarith
  norm_num [pairCenter, m.initial, baseSpeed]
  field_simp
  linarith only [m.turn.scaled m.degree]

/-- The strict derivative needed at the boundary point of the strip. -/
theorem first_speed (ht : 0 < T) : 2*m.turn.val < pairCenter (m.v T) 1 1 := by
  have hc : ContinuousOn (fun t => pairCenter (m.v t) 1 1) (Set.Icc 0 T) :=
    (((m.cont_v 1).add (m.cont_v (1-1))).div_const _).mono Set.Icc_subset_Ici_self
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ (fun t => pairCenter (m.F t) 1 1)
    ht hc (fun t h => m.accel_center 1 1 t h.1)
  have h := m.first_accel hs.1
  rw [he,sub_zero,lt_div_iff₀ ht,zero_mul,sub_pos] at h
  exact m.first_initial.trans_lt h

theorem first_position (ht : 0 < T) : 2*m.turn.val*T < pairCenter (m.X T) 1 1 := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ (fun t => pairCenter (m.v t) 1 1)
    ht ((m.continuous_center 1 1).mono Set.Icc_subset_Ici_self)
    (fun t h => m.velocity_center 1 1 t h.1)
  have h := m.first_speed hs.1
  have hz : pairCenter (m.X 0) 1 1 = 0 := by simp [pairCenter,m.zero]
  rwa [he,hz,sub_zero,sub_zero,lt_div_iff₀ ht] at h

end Motion

end
end HeatKernel.FirstFoot
