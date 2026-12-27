/-
Apply the past force estimate to nested blocks of either parity.
-/
import FirstFoot.InnerSides
import FirstFoot.GapTime
import FirstFoot.PastImpulse

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n i j : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ}

theorem spacing_cont (i : ℤ) :
    ContinuousOn (fun t => spacing (m.X t) i) (Set.Ici 0) :=
  (m.cont i).sub (m.cont (i-1))

theorem spacing_deriv (i : ℤ) (ht : 0 < T) :
    HasDerivAt (fun t => spacing (m.X t) i) (spacing (m.v T) i) T :=
  (m.velocity i _ ht).fun_sub (m.velocity (i-1) _ ht)

theorem skew_zero (i j : ℕ) : skewGap i j (m.X 0) = 0 := by
  simp [skewGap,spacing,m.zero]

theorem skew_deriv (i j : ℕ) (ht : 0 < T) :
    HasDerivAt (fun t => skewGap i j (m.X t)) (skewGap i j (m.v T)) T :=
  (m.spacing_deriv i ht).fun_sub (m.spacing_deriv j ht)

theorem block_work (hb : InnerBlock n i j) (ht : 0 < T) :
    2*Pressure.work (spacing (m.X T) j) (skewGap i j (m.X T)) ≤
      multiplicity i j*(m.impulse i j T)^2 := by
  refine Pressure.past (G := fun t => spacing (m.X t) j)
    (w := fun t => skewGap i j (m.X t)) (v := m.impulse i j)
    (w' := fun t => skewGap i j (m.v t)) (v' := fun t => ∑ k ∈ Ico i j,m.F t k)
    ht (by unfold multiplicity; split <;> norm_num)
    (((m.spacing_cont i).sub (m.spacing_cont j)).mono Set.Icc_subset_Ici_self)
    ((m.impulse_cont i j).mono Set.Icc_subset_Ici_self)
    (m.skew_zero i j) (m.impulse_zero i j)
    (fun _ h => m.skew_deriv i j h.1) (fun _ h => m.impulse_deriv i j h.1)
    ?_ (fun _ h => m.impulse_nonneg hb.center h.1)
    ((m.row T ht).spacing_pos _)
    (fun t h => ⟨(m.row t h.1).spacing_pos _,m.spacing_mono j h.1.le ht.le h.2.le⟩)
    (fun _ h => m.skew_speed hb h.1) (fun _ h => m.impulse_accel hb h.1)
  intro t h
  rcases h.1.eq_or_lt with he|he
  · rw [← he,m.skew_zero]
  exact m.skew_nonneg hb he

end Motion

end
end HeatKernel.FirstFoot
