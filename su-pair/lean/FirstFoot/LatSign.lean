/-
The sign of a winding sum depends only on the total integer displacement.
-/
import FirstFoot.RadialWitness

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ}

theorem wave_plus (σ : ℕ) (k l : ℤ) :
    wave σ (k+l) = wave σ k * wave σ l := by
  induction l using Int.induction_on with
  | zero => simp [wave]
  | succ i ih => rw [← add_assoc,wave_shift,ih,wave_shift]; ring
  | pred i ih =>
    apply mul_left_cancel₀ (pow_ne_zero σ (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0)))
    rw [← wave_shift,add_assoc,sub_add_cancel,ih,mul_left_comm,← wave_shift,sub_add_cancel]

theorem wave_total (σ : ℕ) (v : Fin n → ℤ) (s : Finset (Fin n)) :
    (∏ i ∈ s, wave σ (v i)) = wave σ (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp [wave]
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,wave_plus]

theorem wave_sq (σ : ℕ) (k : ℤ) : wave σ k * wave σ k = 1 := by
  rw [← sq,← sq_abs,wave_abs,one_pow]

end Lattice

end
end HeatKernel.FirstFoot
