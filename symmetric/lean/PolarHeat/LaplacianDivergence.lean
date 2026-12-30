/-
The trace of the covariant Hessian agrees with the divergence expression in local coordinates.
-/
import PolarHeat.GradientVariation

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section
namespace Flux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {f u : E → ℝ}

local notation "N" => Fin (Module.finrank ℝ E)
local notation "e" => stdOrthonormalBasis ℝ E

variable (p : ∀ᶠ y in 𝓝 x, Positive (g y)) (h : ContDiffAt ℝ ∞ g x)
    (h0 : 0 < volumeFactor (g x)) (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)

def div (A : E → E) (x : E) := ∑ i, ⟪e i,fderiv ℝ A x (e i)⟫

theorem product_rule {A : E → E} (hu : DifferentiableAt ℝ u x) (ha : DifferentiableAt ℝ A x) :
    div (u • A) x = u x * div A x + fderiv ℝ u x (A x) := by
  have he : ∑ i, fderiv ℝ u x (e i) * ⟪e i,A x⟫ = fderiv ℝ u x (A x) := by
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using
      congrArg (fderiv ℝ u x) ((e).sum_repr' (A x))
  simp only [div,fderiv_smul hu ha,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_right,real_inner_smul_right,
    Finset.sum_add_distrib,← Finset.mul_sum,he]

include p h hf in
theorem laplace_eq :
    delta g f x = div (grad g f) x + pair (g x) (fderiv ℝ g x (grad g f x)) / 2 := by
  rw [div,delta,pair,pair,Finset.sum_div,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← lower p.self_of_nhds,grad_variation p h hf,cov_apply]
  unfold dual grad
  ring

def current (g : E → Form E) (f : E → ℝ) :=
  (fun y => volumeFactor (g y)) • grad g f

include p h h0 hf in
theorem in_divergence_form :
    div (current g f) x = volumeFactor (g x) * delta g f x := by
  rw [current,product_rule ((volume_smooth h h0).differentiableAt (by simp))
    ((grad_smooth p h hf).differentiableAt one_ne_zero),volume_derivative p.self_of_nhds h h0,
    laplace_eq p h hf]
  ring
end Flux
end
end PolarHeat.Geometry
