/-
Diagonal approach to a multiple collision with two moving columns.
-/
import FirstFoot.RadialTaylor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ} {F : ℕ → ℕ → ℝ → ℝ} {y : ℝ}

/-- The variables are order in the splitting column, order in the
separate column and displacement of the radial parameter from one. -/
def System (d : ℕ) (y : ℝ) (F : ℕ → ℕ → ℝ → ℝ) :=
  (∀ r k h, HasDerivAt (F r k) (F (r+1) k h + y*F r (k+1) h) h) ∧
  (∀ r, r < d → ∀ k, F r k 0 = 0)

theorem System.expand (h : System d y F) (l r k : ℕ) (hl : r+l ≤ d) :
    Expansion l (F r k) (F (r+l) k 0)
      (F (r+l+1) k 0 + (l+1)*y*F (r+l) (k+1) 0) := by
  induction l generalizing r k with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,one_mul,Nat.add_zero] using order_zero (h.1 r k 0)
  | succ l ih =>
    have h0 := ih (r+1) k (by omega)
    have h1 := ih r (k+1) (by omega)
    have ha := raise (h.1 r k) (h.2 r (by omega) k) (h0.add (h1.scale y))
    rw [h.2 (r+l) (by omega) (k+1),h.2 (r+l) (by omega) (k+1+1),mul_zero,mul_zero,
      add_zero,add_zero,show r+1+l = r+l+1 by omega] at ha
    rw [Nat.add_succ r l,Nat.cast_succ]
    convert ha using 1
    ring

theorem System.derivative (h : System d y F) :
    HasDerivAt (remove d (F 0 0) (F d 0 0)) ((F (d+1) 0 0 + (d+1)*y*F d 1 0)/(d+1)) 0 := by
  simpa only [Nat.zero_add] using
    (h.expand d 0 0 (by omega)).derivative

end Radial

end
end HeatKernel.FirstFoot
