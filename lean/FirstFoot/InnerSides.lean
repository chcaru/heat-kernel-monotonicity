/-
Sums at the inner and outer endpoints of the block, counting a singleton twice.
-/
import FirstFoot.InnerBlock

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n i j : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} (hb : InnerBlock n i j)

include hb

theorem impulse_outer (ht : 0 < T) :
    -(m.u T ↑(i-1:ℕ) + m.u T j) ≤ m.impulse i j T := by
  obtain ⟨hp,ho,hc⟩ := hb
  have h := m.impulse_nonneg (i := i-1) (j := j+1) (by omega) ht
  rw [impulse,sum_Ico_eq_sub _ (by omega),sum_range_succ] at h
  rw [impulse,sum_Ico_eq_sub _ ho.le]
  have hi := sum_range_succ (fun k : ℕ => m.u T k) (i-1)
  rw [Nat.sub_add_cancel hp] at hi
  linarith only [h,hi]

theorem impulse_inner (ht : 0 < T) :
    m.u T i + m.u T ↑(j-1:ℕ) ≤ (multiplicity i j-1)*m.impulse i j T := by
  obtain ⟨_,ho,hc⟩ := hb
  rcases eq_or_lt_of_le (show i+1 ≤ j by omega) with h|h
  · subst j
    rw [impulse,sum_Ico_eq_sub _ ho.le,sum_range_succ,multiplicity,if_pos rfl,
      Nat.add_sub_cancel]
    linarith
  · have hh := m.impulse_nonneg (i := i+1) (j := j-1) (by omega) ht
    rw [impulse,sum_Ico_eq_sub _ (by omega),sum_range_succ] at hh
    rw [impulse,sum_Ico_eq_sub _ ho.le,multiplicity,if_neg (by omega)]
    have hj := sum_range_succ (fun k : ℕ => m.u T k) (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hj
    linarith only [hh,hj]

theorem skew_increment :
    skewGap i j (m.v T) =
      (m.u T i + m.u T ↑(j-1:ℕ)) - (m.u T ↑(i-1:ℕ) + m.u T j) := by
  obtain ⟨hp,ho,hc⟩ := hb
  unfold skewGap spacing u baseSpeed
  rw [show (↑(j-1:ℕ):ℤ) = (j:ℤ)-1 by omega,show (↑(i-1:ℕ):ℤ) = (i:ℤ)-1 by omega]
  push_cast
  ring

theorem skew_speed (ht : 0 < T) :
    skewGap i j (m.v T) ≤ multiplicity i j*m.impulse i j T := by
  rw [m.skew_increment hb]
  linarith only [m.impulse_inner hb ht,m.impulse_outer hb ht]

end Motion

end
end HeatKernel.FirstFoot
