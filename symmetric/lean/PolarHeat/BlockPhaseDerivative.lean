/-
Directional derivative of the phase-adjusted first elementary sum.
-/
import PolarHeat.BlockPhase

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

namespace Blocks

variable {n d k l : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V} {i j : Fin n}
    {L : Submodule ℤ V} {ι : Type} [Fintype ι] {R : ι → Factor V}

def slope (u v : ℝ) : ℂ := cis u * ((2*π*v:ℝ) * Complex.I)

lemma phase_deriv (u v : ℝ) :
    HasDerivAt (fun t : ℝ => cis (u+t*v)) (slope u v) 0 := by
  have hd := (((((hasDerivAt_id' (0:ℝ)).mul_const v).const_add u).const_mul
    (2*π)).ofReal_comp.mul_const Complex.I).cexp
  simp only [zero_mul,add_zero,one_mul] at hd
  exact hd

lemma slope_re (u v : ℝ) : (slope u v).re = -2*π*v*sin (2*π*u) := by
  rw [slope,cis,Complex.mul_re,Complex.exp_ofReal_mul_I_im]
  simp
  ring

lemma sum_deriv (d : ℕ) (r : ℝ) (e : Fin n → V) (x y : V) :
    HasDerivAt (fun t : ℝ => sumPhase d r e (x+t • y))
      (∑ i, slope (atIndex r e x i + p d) (atIndex r e y i)) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have he (t : ℝ) : atIndex r e (x+t • y) i + p d =
      atIndex r e x i + p d + t*atIndex r e y i := by
    simp only [atIndex,inner_add_right,real_inner_smul_right]
    ring
  simp_rw [he]
  exact phase_deriv _ _

end Blocks
end
end PolarHeat.TypeA
