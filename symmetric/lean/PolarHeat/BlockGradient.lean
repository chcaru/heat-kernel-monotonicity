/-
All coordinate components of the squared-modulus derivative, in arbitrary trace-zero directions.
-/
import PolarHeat.BlockPhaseDerivative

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

def sign (k : ℕ) (i : Fin n) : ℝ := if i.val < k then 1 else if i.val < 2*k then -1 else 0

lemma sine (d k : ℕ) (i : Fin n) :
    sin (2*π*(values d k i+p d)) = -(sign k i * sin (π*p d)) := by
  have he : 2*π*(p d+b d) = π*p d+π := by unfold b;ring
  have hh : 2*π*b d = π-π*p d := by unfold b;ring
  rw [values,sub_add_cancel,sign]
  split_ifs <;> first | omega | simp [he,hh,sin_add_pi,sin_pi_sub]

variable (g : Sizes n d k)
include g

theorem Sizes.gradient (h : Frame r e) (y : V) :
    HasDerivAt (fun t : ℝ => ‖elementary r e 1 (assemble e (values d k) + t • y)‖^2)
      (4*π*amplitude n d k * sin (π*p d) * ∑ i, sign k i * atIndex r e y i) 0 := by
  have hd := (sum_deriv d r e (assemble e (values d k)) y).norm_sq
  simp only [norm_eq,zero_smul,add_zero,g.sumPhase_eq h,Complex.inner,Complex.conj_ofReal,
    Complex.re_mul_ofReal,Complex.re_sum,h.coordinates g.center,slope_re,sine] at hd
  convert! hd using 1
  rw [mul_sum,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Blocks
end
end PolarHeat.TypeA
