/-
The phase and amplitude of the first elementary sum at the three-block point.
-/
import PolarHeat.BlockAmplitude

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

def sumPhase (d : ℕ) (r : ℝ) (e : Fin n → V) (x : V) : ℂ :=
  ∑ i, cis (atIndex r e x i + p d)

lemma sum_eq (d : ℕ) (r : ℝ) (e : Fin n → V) (x : V) :
    sumPhase d r e x = elementary r e 1 x * cis (p d) := by
  rw [sumPhase,elementary_one,sum_mul]
  exact sum_congr rfl fun _ _ => cis_add _ _

lemma norm_eq (d : ℕ) (r : ℝ) (e : Fin n → V) (x : V) :
    ‖sumPhase d r e x‖^2 = ‖elementary r e 1 x‖^2 := by
  rw [sum_eq,norm_mul,mul_pow,Complex.sq_norm,Complex.sq_norm,cis_sq,mul_one]

lemma phases (d : ℕ) : cis (p d + b d) + cis (b d) = -2 * ((cos (π*p d):ℝ):ℂ) := by
  have he : 2*π*(p d+b d) = π*p d+π := by unfold b;ring
  have hh : 2*π*b d = π-π*p d := by unfold b;ring
  rw [cis,cis,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,he,hh,
    cos_add_pi,cos_pi_sub,sin_add_pi,sin_pi_sub]
  push_cast
  ring

variable (g : Sizes n d k)
include g

lemma Sizes.sumPhase_eq (h : Frame r e) :
    sumPhase d r e (assemble e (values d k)) = amplitude n d k := by
  simp only [sumPhase,h.coordinates g.center]
  rw [g.total cis,phases,show cis 0 = 1 by simp [cis],amplitude]
  push_cast
  ring

lemma Sizes.phase_eq (h : Frame r e) :
    elementary r e 1 (assemble e (values d k)) = cis (-p d) * amplitude n d k := by
  conv_rhs => rw [← g.sumPhase_eq h,sum_eq,mul_left_comm,← cis_add,neg_add_cancel]
  simp [cis]

end Blocks
end
end PolarHeat.TypeA
