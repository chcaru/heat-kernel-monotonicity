/-
A strict center bound across sizes from the adjacent determinant equation.
-/
import FirstFoot.MaxPair
import FirstFoot.SpeedBarrier

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

variable {n r : ℕ} {T : ℝ}

/-- The adjacent equation between trajectories, using the constructed
tilted mass function for the previous row. -/
def Adjacent (D : ℝ) (X : Trajectory n) (Z : Trajectory r) :=
  ∀ (t : ℝ) (ht : 0 < t), ∃ g : ℤ → ℝ,
    Field signedBose (Z.X t) (correction g) ∧
    ∀ i, Z.v t i/2 = g i + D - ((X.row t ht).tilt ht (Z.X t i)).mean

namespace Motion

variable {X : Trajectory n} {Z : Trajectory r} {m : ℕ} (M : Motion m (slot+1))

theorem peak_speed (ha : Adjacent M.turn.val X Z) (ht : 0 < T) (hc : Covered (X.X T) (M.first T))
    (i : ℤ) (hi : M.first T ≤ pairCenter (Z.X T) 1 i)
    (hm : ∀ j, pairCenter (Z.X T) 1 j ≤ pairCenter (Z.X T) 1 i) :
    pairCenter (Z.v T) 1 i < pairCenter (M.chart.v T) 1 1 := by
  obtain ⟨g,hg,hd⟩ := ha T ht
  have hl := regular_pair (Z.row T ht).strict hg hm
  have hr := X.row T ht
  have hu := tilted_pair hc (show 2*M.first T ≤ Z.X T i+Z.X T (1-i) by
    unfold pairCenter at hi
    linarith only [hi]) (hr.tilt_mean ht _) (hr.tilt_mean ht _)
  apply lt_of_le_of_lt _ (M.chart_speed ht)
  unfold pairCenter
  linarith only [hl,hu,hd i,hd (1-i)]

theorem next_cover (ha : Adjacent M.turn.val X Z)
    (hc : ∀ t, 0 < t → Covered (X.X t) (M.first t)) (ht : 0 < T) :
    Covered (Z.X T) (M.first T) := by
  have hn := (Z.row T ht).degree_pos ht
  let w := fun i t => pairCenter (Z.X t) 1 i - M.first t
  let v := fun i t => pairCenter (Z.v t) 1 i - pairCenter (M.chart.v t) 1 1
  have hm (i : ℤ) (_ : i ∈ labels r) (t : ℝ) (ht' : 0 < t)
      (hw : 0 < w i t) (hm : ∀ j ∈ labels r, w j t ≤ w i t) : v i t < 0 := by
    refine sub_neg.mpr (M.peak_speed ha ht' (hc t ht') i (sub_pos.mp hw).le fun j => ?_)
    rw [← (Z.row t ht').center_mod 1 j]
    exact (sub_le_sub_iff_right (M.first t)).mp (hm _ (mod_mem hn))
  intro i
  have h := speed_barrier (labels r) w v
    (fun j _ => (Z.continuous_center 1 j).sub (M.chart.continuous_center 1 1))
    (fun j _ => by simp [w,first,pairCenter,M.chart.zero,Z.zero])
    (fun j _ t h => (Z.velocity_center 1 j t h).fun_sub (M.chart.velocity_center 1 1 t h))
    hm ht _ (mod_mem (k := i) hn)
  unfold w at h
  rw [(Z.row T ht).center_mod] at h
  unfold pairCenter at h
  linarith only [h]

theorem next_strict (ha : Adjacent M.turn.val X Z)
    (hc : ∀ t, 0 < t → Covered (X.X t) (M.first t)) (ht : 0 < T) (i : ℤ) :
    pairCenter (Z.X T) 1 i < M.first T := by
  by_contra! hi
  have hl (t : ℝ) (ht' : 0 < t) (j : ℤ) : pairCenter (Z.X t) 1 j ≤ M.first t := by
    unfold pairCenter
    linarith only [M.next_cover ha hc ht' j]
  have hv := M.peak_speed ha ht (hc T ht) i hi (fun j => (hl T ht j).trans hi)
  have hd := (Z.velocity_center 1 i T ht).fun_sub (M.chart.velocity_center 1 1 T ht)
  apply (sub_neg.mpr hv).not_ge
  refine speed_at_max ht le_rfl ?_ hd
  intro t h
  change pairCenter (Z.X t) 1 i-M.first t ≤ pairCenter (Z.X T) 1 i-M.first T
  refine le_trans ?_ (sub_nonneg.mpr hi)
  rcases h.1.eq_or_lt with he|he
  · rw [← he]
    simp [first,pairCenter,Z.zero,M.chart.zero]
  exact sub_nonpos.mpr (hl t he i)

end Motion

end
end HeatKernel.FirstFoot
