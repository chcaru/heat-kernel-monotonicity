/-
The running integral gives the exact reflection law for the spatial score and the cyclic masses.
-/
import FirstFoot.IntegerDrift

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

theorem slopeZ_reverse (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    slopeZ m (1-D) (m-j) T = -slopeZ m D j T := by
  have hE : 1-D ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hD.2,sub_lt_self _ hD.1⟩
  have h := runningZ hm hE ht (m-j)
  rw [show lossZ hm hE (m-j) = fun t => -lossZ hm hD j t from funext (lossZ_reverse hm hD j)]
    at h
  simp only [intervalIntegral.integral_neg,mul_neg] at h
  have he := tendsto_nhds_unique h (runningZ hm hD ht j).neg
  exact neg_injective he

theorem mass_reverse (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    mass m (1-D) T (m-1-j) = mass m D T j := by
  rw [mass,mass,gapZ,gapZ,show (m:ℤ)-1-j+1 = m-j by omega,show (m:ℤ)-1-j = m-(j+1) by omega,
    slopeZ_reverse hm hD ht,slopeZ_reverse hm hD ht,neg_sub_neg]

theorem last_symmetric (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) :
    mass m (1-D) T m = mass m D T m := by
  have h := mass_reverse hm hD ht (-1)
  rw [sub_neg_eq_add,sub_add_cancel] at h
  rw [h,← periodic hm ht hD (-1),show -1+(↑(m+1:ℕ):ℤ) = m by omega]

end SignedChange

end
end HeatKernel.FirstFoot
