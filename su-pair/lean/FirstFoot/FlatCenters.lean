/-
Reflection order at all the centers needed for a flat lower row.
-/
import FirstFoot.Displacement

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

variable {n : ℕ} {T : ℝ} (m : Trajectory n)

theorem flat_centers {a : ℤ} (ha : -1 ≤ a) (hb : a ≤ n-2) (he : m.flatEnd) (i : ℤ)
    (hi : i ∈ representatives n a) :
    Tendsto (fun t => pairCenter (m.X t) a i / t) atTop (𝓝 (if i ≤ a then 1 else 0)) := by
  rw [mem_reps] at hi
  have hx := he i (by omega) (by omega)
  have heq (t : ℝ) :
      pairCenter (m.X t) a i / t = (m.X t i/t+m.X t (a-i)/t)/2 := by
    rw [pairCenter,div_right_comm,add_div]
  simp_rw [heq]
  split_ifs with h
  · have hy := he (a-i) (by omega) (by omega)
    simpa only [show ((1:ℝ)+1)/2 = 1 by ring] using (hx.add hy).div_const 2
  have hy := he (a-i+n) (by omega) (by omega)
  have hz : Tendsto (fun t => m.X t (a-i)/t) atTop (𝓝 (1-2)) := by
    refine (hy.sub (tendsto_const_nhds (x := (2:ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [(m.row t ht).shift]
    field_simp
    ring
  simpa only [show ((1:ℝ)+(1-2))/2=0 by ring] using (hx.add hz).div_const 2

theorem flat_folds {a : ℤ} (ha : -1 ≤ a) (hb : a ≤ n-2) (he : m.flatEnd) (hT : 0 < T) : Folded n (m.X T) a := by
  refine m.reflect (fun i => if i ≤ a then 1 else 0) (m.flat_centers ha hb he) ?_ hT
  intro i _ j _ hij
  dsimp
  split_ifs <;> first | omega | norm_num

end Trajectory

end
end HeatKernel.FirstFoot
