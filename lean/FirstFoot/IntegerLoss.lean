/-
The mean deficit gains one for each full period and changes sign on reflection.
-/
import FirstFoot.IntegerLift

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

def lossZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j : ℤ) (t : ℝ) :=
  if ht : 0 < t then (j:ℝ) - (windingZ hm ht hD j).mean else 0

theorem lossZ_nat (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) {r : ℕ} (hr : 0 < r) :
    lossZ (show 0 < m by omega) hD r = loss hm hr hD := by
  funext t
  unfold lossZ loss
  split
  · rw [windingZ_nat _ _ _ hr]
    push_cast
    rfl
  rfl

theorem lossZ_period (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    lossZ hm hD (j+↑(m+1:ℕ)) T = lossZ hm hD j T + 1 := by
  rw [lossZ,lossZ,dif_pos ht,dif_pos ht,windingZ_period,IntegerLaw.mean_shift]
  push_cast
  ring

theorem lossZ_lift (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j p : ℤ) :
    lossZ hm hD (j+p*↑(m+1:ℕ)) T = lossZ hm hD j T + p := by
  simpa only [mul_one] using affine_shift (f := fun i => lossZ hm hD i T)
    (lossZ_period hm hD ht) j p

theorem lossZ_reverse (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j : ℤ) (t : ℝ) :
    lossZ hm (show 1-D ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr hD.2,sub_lt_self _ hD.1⟩)
      (m-j) t = -lossZ hm hD j t := by
  unfold lossZ
  split
  · rw [windingZ_reverse hm _ hD,IntegerLaw.reflect_mean]
    push_cast
    ring
  simp

end SignedChange

end
end HeatKernel.FirstFoot
