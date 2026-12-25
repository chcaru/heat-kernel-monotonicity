/-
The ordinary alternating sine product in traceless coordinates.
-/
import FirstFoot.LatMatch

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

open Radial

variable {d : ℕ}

def delta (u : Vec (d+2)) :=
  (∏ i : Fin d, sin (π*(u 1-u i.succ.succ))*sin (π*(u 0-u i.succ.succ))) *
    sin (π*(u 0-u 1))

theorem turns_delta (d : ℕ) (y s : ℝ) :
    delta (s • lift d y) = sin (π*s)^d * sin (π*(s*y))^d * sin (π*(s*y-s)) := by
  have hn : (1 : Fin (d+2)) = (0 : Fin (d+1)).succ := rfl
  have h0 (i : Fin d) : (s • lift d y) 0 - (s • lift d y) i.succ.succ = s*y := by
    simp only [Pi.smul_apply,smul_eq_mul,lift,Fin.cons_zero,Fin.cons_succ]
    ring
  have h1 (i : Fin d) : (s • lift d y) 1 - (s • lift d y) i.succ.succ = s := by
    rw [hn]
    simp only [Pi.smul_apply,smul_eq_mul,lift,Fin.cons_zero,Fin.cons_succ]
    ring
  have h2 : (s • lift d y) 0 - (s • lift d y) 1 = s*y-s := by
    rw [hn]
    simp only [Pi.smul_apply,smul_eq_mul,lift,Fin.cons_zero,Fin.cons_succ]
    ring
  simp only [delta,h0,h1,h2,prod_const,card_univ,Fintype.card_fin,mul_pow]

theorem parity (d : ℕ) (y s : ℝ) :
    sineProduct d y s = (-1:ℝ)^(d+1) * delta (s • lift d y) := by
  rw [sineProduct,turns_delta,mul_sub π s 1,mul_one,sin_sub_pi,
    show π*(s*y-(s-1)) = π*(s*y-s)+π by ring,sin_add_pi,neg_eq_neg_one_mul (sin (π*s)),
    mul_pow,pow_succ]
  ring

end Lattice

end
end HeatKernel.FirstFoot
