/-
The wrapped Gaussian for an arbitrary vector of eigenvalue turns, including collisions.
-/
import FirstFoot.LatRaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

/-- Count all later turns representing the same point on the unit circle. -/
def orders (u : Vec n) : Orders n :=
  fun i => ∑ j, if i < j ∧ wall (u i-u j) then 1 else 0

def sine (u : Vec n) :=
  ∏ i, ∏ j, if i < j then factor (u i-u j) else 1

def factors (u : Vec n) : ℝ := ∏ i, ((orders u i).factorial:ℝ)

def normal (u : Vec n) := factors u * sine u

/-- The traceless Gaussian sum divided by the first nonzero sine terms
and the Taylor factorials. The overall heat constant is omitted. -/
def wrap (t : ℝ) (u : Vec n) := level (orders u) t u 0 / normal u

theorem normal_ne (u : Vec n) : normal u ≠ 0 := by
  refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) (prod_ne_zero_iff.mpr ?_)
  · intro i _
    exact_mod_cast (Nat.factorial_ne_zero (orders u i))
  intro i _
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  split
  · exact factor_ne _
  exact one_ne_zero

theorem wrap_sum (u : Vec n) {t : ℝ} (ht : 0 < t) :
    HasSum (fun v : Fiber n 0 =>
      (Matrix.of fun i j => iteratedDeriv (orders u j)
        (fun z => z^(consecutive n i)*exp (-t*z^2)) (v.val j+u j)).det / normal u)
      (wrap t u) := by
  apply ((summation (orders u) u ht 0).div_const (normal u)).congr_fun
  intro v
  simp only [entry_eq,lifted]

end Lattice

end
end HeatKernel.FirstFoot
