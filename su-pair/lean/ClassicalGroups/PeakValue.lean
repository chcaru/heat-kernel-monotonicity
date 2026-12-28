/-
Variation of the normalized radial value from midpoint to maximum.
-/
import ClassicalGroups.MidValue

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
def valueCost (C : ℝ) := 250*(C+10000)+144*(C+10000)^2

namespace Fine
variable (W : Fine m T z C)
include W

theorem variation_between (hw : w ∈ Set.Icc (0:ℝ) 1) (he : variation m T w = 0)
    (hv : v ∈ Set.uIcc (1/2) w) : |variation m T v| ≤ (C+10000)*unit m := by
  have hi := Set.uIcc_subset_Icc half_in hw hv
  have hd := W.decreasing.antitoneOn
  have hh := abs_le.mp W.half_variation
  rw [abs_le]
  rcases Set.mem_uIcc.mp hv with h|h
  · exact ⟨by linarith [hd hi hw h.2,W.r_pos],(hd half_in hi h.1).trans hh.2⟩
  exact ⟨hh.1.trans (hd hi half_in h.2),by linarith [hd hw hi h.1,W.r_pos]⟩

theorem gain (hw : w ∈ Set.Icc (0:ℝ) 1) (he : variation m T w = 0) :
    |objective m T w-objective m T (1/2)| ≤ 144*(C+10000)^2*delta m z*unit m^2 := by
  obtain ⟨v,hv,h⟩ := compare_points half_in hw
    (g := fun x => unit m*exp (height m T x)*variation m T x) (fun _ hx => W.d_objective hx)
  have hi := Set.uIcc_subset_Icc half_in hw hv
  have hp := W.u_pos
  have hs := W.cost
  have h₁ := mul_le_mul_of_nonneg_left (W.exp_bound hi) hp.le
  have h₂ := mul_le_mul h₁ (W.variation_between hw he hv) (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul h₂ (W.displacement hw he) (abs_nonneg _) (by positivity)
  have hc := mul_le_mul_of_nonneg_left W.u_delta
    (show 0 ≤ 6*(C+10000)^2*unit m^2 by positivity)
  rw [h,abs_mul,abs_mul,abs_of_pos (mul_pos hp (exp_pos _))]
  linarith only [h₃,hc]

theorem value_estimate (hw : w ∈ Set.Icc (0:ℝ) 1) (he : variation m T w = 0) :
    |objective m T w-expected m z| ≤ valueCost C*delta m z*unit m^2 := by
  refine (abs_sub_le _ (objective m T (1/2)) _).trans
    ((add_le_add (W.gain hw he) W.midpoint).trans_eq ?_)
  rw [valueCost]
  ring

end Fine
end
end HeatKernel.FirstFoot.Layer
