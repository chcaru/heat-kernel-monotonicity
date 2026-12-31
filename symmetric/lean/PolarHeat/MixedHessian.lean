/-
Polarization of the quadratic Hessian used in the contraction formulas.
-/
import PolarHeat.KoszulSymmetry
import PolarHeat.MetricContraction

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem mixed {f : E → ℝ} (hg : DifferentiableAt ℝ g x) (hp : ∀ᶠ y in 𝓝 x, Positive (g y))
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    (Geometry.cov g f x v w + Geometry.cov g f x w v) / 2 =
      second f x v w - fderiv ℝ f x (symbols g x v w) := by
  have p := hp.self_of_nhds
  let u := (g x).inverse (fderiv ℝ f x)
  have hu : g x u = fderiv ℝ f x := DFunLike.congr_fun p.invertible.self_comp_inverse (fderiv ℝ f x)
  have he : fderiv ℝ f x (symbols g x v w) = g x (symbols g x v w) u :=
    (DFunLike.congr_fun hu.symm _).trans (p.symm ..)
  have hs : second f x w v = second f x v w := hf.isSymmSndFDerivAt (by simp) w v
  rw [Geometry.cov_apply,Geometry.cov_apply,hs,he,identity p,differential_symmetric hg hp u w v]
  unfold u
  ring

end Geometry.Tensor
end
end PolarHeat
