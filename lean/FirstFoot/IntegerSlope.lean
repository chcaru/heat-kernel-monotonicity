/-
The uncorrected spatial logarithmic derivative, with no lower bound on the label.
-/
import FirstFoot.IntegerLoss

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

def slopeZ (m : ℕ) (D : ℝ) (j : ℤ) (t : ℝ) :=
  SliceLimit.score m D t j - m*(cos (π*D)*π/sin (π*D))

theorem slopeZ_nat (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (r : ℕ) :
    slopeZ m D r T = Mixed.indexedSlope m r D T :=
  (SliceLimit.slope_formula r hm ht hD.1 hD.2).symm

theorem slopeZ_lift (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j p : ℤ) :
    slopeZ m D (j+p*↑(m+1:ℕ)) T = slopeZ m D j T - 2*p*T := by
  have h (i : ℤ) : slopeZ m D (i+↑(m+1:ℕ)) T = slopeZ m D i T + -(2*T) := by
    rw [slopeZ,slopeZ,SliceLimit.score,SliceLimit.score,
      SlopeLimit.level_period hm ht hD.1 hD.2]
    ring
  rw [affine_shift (f := fun i => slopeZ m D i T) h]
  ring

theorem mixedZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    HasDerivAt (slopeZ m D j) (-2*lossZ (show 0 < m by omega) hD j T) T := by
  have hm' : 0 < m := by omega
  obtain ⟨k,hk,p,rfl⟩ := positive_lift m j
  have h := (exact_derivative hm hk hD ht).fun_sub ((hasDerivAt_id' T).const_mul (2*(p:ℝ)))
  rw [lossZ_lift hm' hD ht,lossZ_nat hm hD hk]
  apply (h.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [slopeZ_lift hm' hD hu,slopeZ_nat hm' hD hu]

end SignedChange

end
end HeatKernel.FirstFoot
