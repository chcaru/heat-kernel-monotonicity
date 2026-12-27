/-
The adjacent smaller array may have degree three. The arbitrary-degree
trajectory version of the reflection theorem applies to this array.
Its terminal positions all have slope one on a fundamental period.
-/
import FirstFoot.Ordered

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

variable {n : ℕ} {T : ℝ} (m : Trajectory n)

def flatEnd : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < n → Tendsto (fun t => m.X t i / t) atTop (𝓝 1)

theorem flat_center (hn : 3 ≤ n) (he : m.flatEnd) (i : ℤ)
    (hi : i ∈ representatives n 1) :
    Tendsto (fun t => pairCenter (m.X t) 1 i / t) atTop (𝓝 (if i ≤ 1 then 1 else 0)) := by
  rw [mem_reps] at hi
  have hx := he i (by omega) (by omega)
  have heq (t : ℝ) :
      pairCenter (m.X t) 1 i / t = (m.X t i/t+m.X t (1-i)/t)/2 := by
    rw [pairCenter,div_right_comm,add_div]
  simp_rw [heq]
  split_ifs with h
  · have hy := he (1-i) (by omega) (by omega)
    simpa only [show ((1:ℝ)+1)/2 = 1 by ring] using (hx.add hy).div_const 2
  have hy := he (1-i+n) (by omega) (by omega)
  have hz : Tendsto (fun t => m.X t (1-i)/t) atTop (𝓝 (1-2)) := by
    refine (hy.sub (tendsto_const_nhds (x := (2:ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [(m.row t ht).shift]
    field_simp
    ring
  simpa only [show ((1:ℝ)+(1-2))/2=0 by ring] using (hx.add hz).div_const 2

theorem flat_fold (hn : 3 ≤ n) (he : m.flatEnd) (hT : 0 < T) : Folded n (m.X T) 1 := by
  refine m.reflect (fun i => if i ≤ 1 then 1 else 0) (m.flat_center hn he) ?_ hT
  intro i _ j _ hij
  dsimp
  split_ifs <;> first | omega | norm_num

end Trajectory

end
end HeatKernel.FirstFoot
