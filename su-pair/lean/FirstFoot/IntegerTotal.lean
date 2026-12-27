/-
All labels have a finite signed integral after subtracting their full-turn drift.
-/
import FirstFoot.IntegerEnds

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

def centeredLoss (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j : ℤ) (t : ℝ) :=
  lossZ hm hD j t - turn m j

theorem centered_eq (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    centeredLoss hm hD j T = lossZ hm hD (residue m j) T := by
  have h := lossZ_lift hm hD ht (residue m j) (turn m j)
  rw [split_label] at h
  rw [centeredLoss,h,add_sub_cancel_right]

theorem runningZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    Tendsto (fun a => 2*(∫ t in a..T, lossZ hm hD j t)) (𝓝[>] (0:ℝ))
      (𝓝 (-slopeZ m D j T)) := by
  have h := (startZ hm hD j).sub_const (slopeZ m D j T)
  rw [zero_sub] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (finiteZ hm hD j ha ht).2.symm

theorem totalZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j : ℤ) :
    Tendsto (fun x : ℝ × ℝ => 2*(∫ t in x.1..x.2, centeredLoss hm hD j t))
      ((𝓝[>] (0:ℝ)) ×ˢ atTop) (𝓝 (SliceLimit.deficit m (residue m j) D)) := by
  have hf : Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝[>] (0:ℝ)) := tendsto_fst
  have hg : Tendsto Prod.snd ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)) atTop := tendsto_snd
  have h := ((startZ hm hD (residue m j)).comp hf).sub ((endZ hm hD j).comp hg)
  rw [zero_sub,neg_neg] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually self_mem_nhdsWithin,hg.eventually (eventually_gt_atTop (0:ℝ))]
    with x hx hy
  have hu : uIcc x.1 x.2 ⊆ Ioi (0:ℝ) :=
    fun _ hu => lt_of_lt_of_le (lt_min hx hy) hu.1
  have he : EqOn (centeredLoss hm hD j) (lossZ hm hD (residue m j)) (uIcc x.1 x.2) :=
    fun _ ht => centered_eq hm hD (hu ht) j
  rw [intervalIntegral.integral_congr he,(finiteZ hm hD _ hx hy).2,
    Function.comp_apply,Function.comp_apply,center_eq hm hD hy,slopeZ_nat hm hD hy]

end SignedChange

end
end HeatKernel.FirstFoot
