/-
The finite time identity for every integer winding label.
-/
import FirstFoot.IntegerSlope

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

theorem finiteZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j : ℤ)
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (lossZ hm hD j) volume a b ∧
    2 * (∫ t in a..b, lossZ hm hD j t) =
      slopeZ m D j a - slopeZ m D j b := by
  obtain ⟨r,hr,p,rfl⟩ := positive_lift m j
  obtain ⟨hi,he⟩ := finite hm hr hD ha hb
  have hu : uIcc a b ⊆ Ioi (0:ℝ) :=
    fun _ h => lt_of_lt_of_le (lt_min ha hb) h.1
  have h : EqOn (lossZ hm hD (r+p*↑(m+1:ℕ))) (fun t => loss hm hr hD t + p) (uIcc a b) := by
    intro t ht
    rw [lossZ_lift hm hD (hu ht),lossZ_nat hm hD hr]
  have hc : IntervalIntegrable (fun _ => (p:ℝ)) volume a b := intervalIntegrable_const
  refine ⟨IntervalIntegrable.congr (h.symm.mono uIoc_subset_uIcc) (hi.add hc),?_⟩
  rw [intervalIntegral.integral_congr h,intervalIntegral.integral_add hi hc,
      intervalIntegral.integral_const,smul_eq_mul,slopeZ_lift hm hD ha,slopeZ_lift hm hD hb,
      slopeZ_nat hm hD ha,slopeZ_nat hm hD hb]
  linarith only [he]

end SignedChange

end
end HeatKernel.FirstFoot
