/-
Every ordered pair has positive accumulated contrast at every upper cutoff.
-/
import FirstFoot.IntegerTotal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

def contrastZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (j k : ℤ) (t : ℝ) :=
  lossZ hm hD k t - lossZ hm hD j t

theorem gapZ (m : ℕ) (j k : ℤ) (D t : ℝ) :
    accumulated m j k D t = (slopeZ m D j t - slopeZ m D k t)/2 := by
  rw [slopeZ,slopeZ,SliceLimit.score,SliceLimit.score,accumulated]
  ring

theorem contrast_runningZ (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j k : ℤ) :
    Tendsto (fun a => ∫ t in a..T, contrastZ hm hD j k t) (𝓝[>] (0:ℝ))
      (𝓝 (accumulated m j k D T)) := by
  have h := ((runningZ hm hD ht k).sub (runningZ hm hD ht j)).div_const 2
  rw [neg_sub_neg,← gapZ] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  unfold contrastZ
  rw [intervalIntegral.integral_sub (finiteZ hm hD k ha ht).1 (finiteZ hm hD j ha ht).1]
  ring

theorem mass_integral (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    Tendsto (fun a => (∫ t in a..T, contrastZ hm hD j (j+1) t)/T)
      (𝓝[>] (0:ℝ)) (𝓝 (mass m D T j)) :=
  (contrast_runningZ hm hD ht j (j+1)).div_const T

end SignedChange

end
end HeatKernel.FirstFoot
