/-
Remove the integral number of full turns before taking the limit at infinity.
-/
import FirstFoot.IntegerIntegral

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

theorem startZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j : ℤ) :
    Tendsto (slopeZ m D j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨r,hr,p,rfl⟩ := positive_lift m j
  have h := (SliceLimit.start_slope hr hm hD.1 hD.2).sub
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).const_mul (2*(p:ℝ)))
  rw [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slopeZ_lift hm hD ht,slopeZ_nat hm hD ht]
  rfl

def centeredSlope (m : ℕ) (D : ℝ) (j : ℤ) (t : ℝ) :=
  slopeZ m D j t + 2*turn m j*t

theorem center_eq (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    centeredSlope m D j T = Mixed.indexedSlope m (residue m j) D T := by
  have h := slopeZ_lift hm hD ht (residue m j) (turn m j)
  rw [split_label,slopeZ_nat hm hD ht] at h
  rw [centeredSlope,h,sub_add_cancel]

theorem endZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j : ℤ) :
    Tendsto (centeredSlope m D j) atTop (𝓝 (-SliceLimit.deficit m (residue m j) D)) := by
  refine (SliceLimit.end_slope hm (residue_le m j) hD.1 hD.2).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (center_eq hm hD ht j).symm

end SignedChange

end
end HeatKernel.FirstFoot
