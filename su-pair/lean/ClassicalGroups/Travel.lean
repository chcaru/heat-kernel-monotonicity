/-
The full symmetric family of winding zeros has ordered velocities and period increments 2.
-/
import ClassicalGroups.Expansion
import FirstFoot.GapProbability
import FirstFoot.IndexedSegment

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Middle
noncomputable section

open ThetaRows Winding RayCount

variable {n : ℕ} {T t : ℝ} {z : ℂ}


structure Travel (n : ℕ) where
  path : Trajectory n
  hn : 3 ≤ n
  flat : path.flatEnd
  labels : ∀ t, 0 < t → Lower n t (path.X t)

theorem exists_travel (hn : 3 ≤ n) : Nonempty (Travel n) := by
  let d : EdgeTurn (n+1) := .projection (by omega)
  have hr := DualHeat.rotor_ne d.pos (by linarith only [d.half (by omega)])
  obtain ⟨Y,X,Z,hy,hx,hz⟩ := products_at d (fun r _ => DualHeat.all_turns (by omega) hr r) hn
  let a := (Terminal.data hn d hy hx hz).wr.cooling.triple
  exact ⟨⟨a.lower,hn,a.flat,fun _ ht => lower_of_product (by omega)
    (DualHeat.all_turns (by omega) hr 0) hy ht⟩⟩

namespace Travel

variable (a : Travel n)

def row (ht : 0 < T) : Row n T := ⟨a.path.X T,by have := a.hn;omega,ht,a.labels T ht⟩

include a in
theorem positive : 0 < n := by have := a.hn;omega

theorem terminal (i : ℤ) : ∃ s, Tendsto (fun t => a.path.X t i/t) atTop (𝓝 s) := by
  have hn : 0 < (n:ℤ) := by have := a.hn; omega
  have h := a.flat (i%n) (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
  refine ⟨_,(h.add_const (((i/n:ℤ):ℝ)*2)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have he := (a.path.row t ht).shift_int (i%n) (i/n)
  rw [show i%(n:ℤ)+i/n*n = i by rw [Int.emod_def]; ring] at he
  rw [he]
  field_simp

theorem ordered (ht : 0 < T) : StrictMono (a.path.v T) :=
  a.path.velocity_strict a.positive a.terminal ht

theorem mirror (ht : 0 < T) : a.path.v T (-1) = -a.path.v T 0 := by
  refine (a.path.velocity (-1) T ht).unique
    ((a.path.velocity 0 T ht).neg.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds ht] with t h
  simpa only [sub_zero,row,Pi.neg_apply] using (a.row h).reverse 0

theorem vpos (ht : 0 < T) (i : ℕ) : 0 < a.path.v T i := by
  have h := a.ordered ht (show -1 < (0:ℤ) by decide)
  rw [a.mirror ht] at h
  exact lt_of_lt_of_le (by linarith) ((a.ordered ht).monotone (by positivity : (0:ℤ) ≤ i))

theorem cap (ht : 0 < T) {i : ℕ} (hi : i < n) : a.path.v T i ≤ 2 := by
  have h := (a.ordered ht).monotone (show (i:ℤ) ≤ -1+n by omega)
  rw [a.path.shift_velocity ht,a.mirror ht] at h
  have h0 : 0 < a.path.v T 0 := by simpa using a.vpos ht 0
  linarith

end Travel
end
end HeatKernel.FirstFoot.Middle
