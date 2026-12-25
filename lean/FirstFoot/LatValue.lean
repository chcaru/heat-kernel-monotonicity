/-
An explicit sum over the traceless lattice, independent of the ray parametrization.
-/
import FirstFoot.LatDenominator

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

open Radial

variable {d : ℕ} {t y s : ℝ} {a : Coeff}

/-- The wrapped Gaussian on the stratum with the last d turns equal,
in the normalization of the raw edge coefficient. Values on further
collisions are unused. -/
def kernel (d : ℕ) (t : ℝ) (u : Vec (d+2)) :=
  d.factorial * π^d * level (pattern d) t u 0 / delta u

theorem value (ht : 0 < t) (ha : Radial.Represents d t y s a) :
    kernel d t (s • lift d y) = offWall d t y s a := by
  rw [kernel,numerator ht ha,offWall,parity]
  have he : ((-1:ℝ)^(d+1))⁻¹ = (-1)^(d+1) := by rw [← inv_pow,inv_neg,inv_one]
  simp only [div_eq_mul_inv,mul_inv,he]
  ring

theorem agrees (d : ℕ) (ht : 0 < t) : Agrees d t (kernel d t) := by
  refine ⟨1,zero_lt_one,fun y s _ _ _ _ b hb => ?_⟩
  rw [one_mul]
  exact value ht hb

theorem regular (hy : 0 < y) (hu : y < 1) (hs : 0 < s) (hv : s < 1) :
    delta (s • lift d y) ≠ 0 := by
  have he := sineProduct_ne d hy hu hs hv
  rw [parity] at he
  exact right_ne_zero_of_mul he

end Lattice

end
end HeatKernel.FirstFoot
