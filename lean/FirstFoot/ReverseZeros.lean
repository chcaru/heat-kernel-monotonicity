/-
The original trace condition fixes the reflection axis, even in sizes one and two.
-/
import FirstFoot.ReverseCommon

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t : ℝ} {V : ℤ → ℝ}

theorem Lower.inverted (h : Lower m t V) : Lower m t (fun i => -V (-1-i)) := by
  refine ⟨⟨fun i j hij => neg_lt_neg (h.1.strict (by omega)),fun i => ?_⟩,?_,fun i => ?_⟩
  · have he := h.1.shift (-1-(i+m))
    rw [show -1-(i+(m:ℤ))+m = -1-i by ring] at he
    linarith only [he]
  · have hs (i : ℕ) (hi : i ∈ range m) :
        -V (-1-i) = 2*t - V ↑(m-1-i:ℕ) := by
      rw [mem_range] at hi
      rw [Int.ofNat_sub (by omega : i ≤ m-1),Int.ofNat_sub (by omega : 1 ≤ m),Int.ofNat_one,
        show (m:ℤ)-1-i = -1-i+m by ring,h.1.shift]
      ring
    have he := h.2.1
    rw [trace] at he
    rw [trace,sum_congr rfl hs,sum_sub_distrib,sum_range_reflect (fun i : ℕ => V i),he,
      sum_const,card_range,nsmul_eq_mul]
    ring
  · rw [even_common,h.2.2]

theorem Lower.reverse_all (h : Lower m t V) (hm : 0 < m) (ht : 0 < t) (i : ℤ) :
    V (m-1-i) = 2*t-V i := by
  have he := congrFun ((lower_exists_unique hm ht).unique h.inverted h) i
  rw [show (m:ℤ)-1-i = -1-i+m by ring,h.1.shift]
  linarith only [he]

end ThetaRows

end
end HeatKernel.FirstFoot
