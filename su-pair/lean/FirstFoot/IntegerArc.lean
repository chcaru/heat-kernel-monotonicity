/-
An exact strict comparison after any prescribed number of complete circuits.
-/
import FirstFoot.IntegerSymmetry

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

theorem accumulated_cocycle (m : ℕ) (j k l : ℤ) (D t : ℝ) :
    accumulated m j k D t + accumulated m k l D t = accumulated m j l D t := by
  unfold accumulated
  ring

theorem accumulated_lift (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j k p : ℤ) :
    accumulated m j (k+p*↑(m+1:ℕ)) D T = accumulated m j k D T + p*T := by
  rw [gapZ,gapZ,slopeZ_lift hm hD ht]
  ring

theorem compares (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j k p : ℤ) :
    SignType.sign (accumulated m j k D T - p*T) =
      SignType.sign (k - (j+p*↑(m+1:ℕ))) := by
  have he : accumulated m j k D T - p*T = accumulated m (j+p*↑(m+1:ℕ)) k D T := by
    rw [gapZ,gapZ,slopeZ_lift hm hD ht]
    ring
  rw [he]
  rcases lt_trichotomy (j+p*↑(m+1:ℕ)) k with h|h|h
  · rw [sign_pos (accumulated_pos hm h ht hD),sign_pos (sub_pos.mpr h)]
  · rw [h,accumulated,sub_self,sub_self,zero_div]
    simp
  have hr : accumulated m (j+p*↑(m+1:ℕ)) k D T < 0 := by
    have hh := accumulated_pos hm h ht hD
    unfold accumulated at *
    linarith only [hh]
  rw [sign_neg hr,sign_neg (sub_neg.mpr h)]

end SignedChange

end
end HeatKernel.FirstFoot
