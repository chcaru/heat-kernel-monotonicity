/-
Adjacent integrated contrasts, divided by time, are the masses of a cyclic probability measure.
-/
import FirstFoot.SignedTotal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open SlopeLimit

variable {m j k : ℕ} {D T : ℝ}

def mass (m : ℕ) (D T : ℝ) (i : ℤ) := accumulated m i (i+1) D T / T

theorem mass_pos (hm : 0 < m) (ht : 0 < T) (hD : D ∈ Ioo (0:ℝ) 1) (i : ℤ) :
    0 < mass m D T i :=
  div_pos (accumulated_pos hm (by omega) ht hD) ht

theorem periodic (hm : 0 < m) (ht : 0 < T) (hD : D ∈ Ioo (0:ℝ) 1) :
    Function.Periodic (mass m D T) (↑(m+1:ℕ):ℤ) := by
  intro i
  rw [mass,mass,accumulated,accumulated,add_right_comm i,level_period hm ht hD.1 hD.2,
    level_period hm ht hD.1 hD.2]
  ring

theorem block (m : ℕ) (D T : ℝ) (i : ℤ) (k : ℕ) :
    (∑ s ∈ range k, mass m D T (i+s)) = accumulated m i (i+k) D T / T := by
  unfold mass accumulated
  rw [← Finset.sum_div,← Finset.sum_div]
  have h := Finset.sum_range_sub' (fun l : ℕ => level m T D (i+l)) k
  simp only [Nat.cast_succ,Nat.cast_zero,add_zero,← add_assoc] at h
  rw [h]

theorem probability (hm : 0 < m) (ht : 0 < T) (hD : D ∈ Ioo (0:ℝ) 1) (i : ℤ) :
    ∑ s ∈ range (m+1), mass m D T (i+s) = 1 := by
  rw [block,accumulated,level_period hm ht hD.1 hD.2]
  field_simp
  ring

theorem terminal_block (hm : 0 < m) (ht : 0 < T) (hD : D ∈ Ioo (0:ℝ) 1) :
    T*(1-mass m D T m) = accumulated m 0 m D T := by
  have h := probability hm ht hD 0
  rw [sum_range_succ,block,zero_add] at h
  rw [← eq_sub_of_add_eq h,mul_div_cancel₀ _ ht.ne']

end SignedChange

end
end HeatKernel.FirstFoot
