/-
The Green identity at a point for two twice continuously differentiable scalar functions.
-/
import PolarHeat.LaplacianDivergence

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

def bracket (g : E → Form E) (u f : E → ℝ) := u • current g f - f • current g u

include p h h0 hf

theorem current_smooth : ContDiffAt ℝ 1 (current g f) x :=
  ((volume_smooth h h0).of_le (by simp)).smul (grad_smooth p h hf)

include hu

theorem bracket_smooth : ContDiffAt ℝ 1 (bracket g u f) x :=
  ((hu.of_le (by norm_num)).smul (current_smooth p h h0 hf)).sub
    ((hf.of_le (by norm_num)).smul (current_smooth p h h0 hu))

omit h h0 hf hu in
theorem paired : fderiv ℝ u x (current g f x) = fderiv ℝ f x (current g u x) := by
  have ht : g x (grad g u x) (grad g f x) = g x (grad g f x) (grad g u x) :=
    p.self_of_nhds.symm _ _
  have he (v : E → ℝ) : g x (grad g v x) = fderiv ℝ v x := pairing p.self_of_nhds _
  rw [he,he] at ht
  change fderiv ℝ u x (volumeFactor (g x) • grad g f x) =
    fderiv ℝ f x (volumeFactor (g x) • grad g u x)
  rw [map_smul,map_smul,ht]

theorem bracket_div :
    div (bracket g u f) x = volumeFactor (g x) * (u x * delta g f x - f x * delta g u x) := by
  have h1 := hu.differentiableAt (by norm_num)
  have h2 := hf.differentiableAt (by norm_num)
  have h3 := (current_smooth p h h0 hf).differentiableAt one_ne_zero
  have h4 := (current_smooth p h h0 hu).differentiableAt one_ne_zero
  have hsub : div (bracket g u f) x = div (u • current g f) x - div (f • current g u) x := by
    simp only [bracket,div,fderiv_sub (h1.smul h3) (h2.smul h4),
      _root_.sub_apply,inner_sub_right,Finset.sum_sub_distrib]
  rw [hsub,product_rule h1 h3,product_rule h2 h4,paired p,
    in_divergence_form p h h0 hf,in_divergence_form p h h0 hu]
  ring
end Flux
end
end PolarHeat.Geometry
