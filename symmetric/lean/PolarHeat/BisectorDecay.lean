/-
A strict distance gap absorbs the factor of inverse time in the finite term of the normalized mixed derivative.
-/
import PolarHeat.BisectorExpansion
import PolarHeat.MeshExponential

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

lemma suppress (he : e < d)
    (h : ∀ u < d, Tendsto (fun t => scale weight u t * f t) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t => scale weight e t * f t / t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let r := (d+e)/2
  have hr : r < d := by unfold r;linarith
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hh := (h r hr).abs
  rw [abs_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [Geometry.Stencil.absorb (sub_pos.mpr he) 1 1,self_mem_nhdsWithin]
    with t ht hp
  have hp' : 0 < t := hp
  have he' : exp (e / (2*t)) = exp (-(d-e)/(4*t)) * exp (r/(2*t)) := by
    rw [← exp_add]
    congr 1
    unfold r
    ring
  simp only [Geometry.Stencil.step,pow_one] at ht
  simp only [Function.comp_apply,scale,abs_div,abs_of_pos hp',abs_mul,abs_of_pos (exp_pos _),he']
  convert! mul_le_mul_of_nonneg_right ht
    (show 0 ≤ |weight t| * exp (r/(2*t)) * |f t| by positivity) using 1 <;> ring

end Bisector
end
end PolarHeat
