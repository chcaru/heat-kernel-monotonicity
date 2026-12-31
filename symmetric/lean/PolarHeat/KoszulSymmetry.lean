/-
Torsion and metric identities for the Christoffel coefficients of a smooth positive symmetric tensor.
-/
import PolarHeat.ChristoffelMap

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem differential_symmetric (hg : DifferentiableAt ℝ g x)
    (hp : ∀ᶠ y in 𝓝 x, Positive (g y)) (u v w : E) :
    fderiv ℝ g x u v w = fderiv ℝ g x u w v := by
  have he : (fun y => g y v w) =ᶠ[𝓝 x] (fun y => g y w v) :=
    hp.mono fun _ h => h.symm v w
  rw [← tensor_deriv hg,← tensor_deriv hg,he.fderiv_eq]

theorem symbols_symmetric (hg : DifferentiableAt ℝ g x)
    (hp : ∀ᶠ y in 𝓝 x, Positive (g y)) (u v : E) :
    symbols g x u v = symbols g x v u := by
  have hi := hp.self_of_nhds
  apply hi.invertible.injective
  ext w
  rw [identity hi,identity hi,differential_symmetric hg hp w u v,add_comm]

theorem symbols_metric (hg : DifferentiableAt ℝ g x)
    (hp : ∀ᶠ y in 𝓝 x, Positive (g y)) (u v w : E) :
    fderiv ℝ g x u v w = g x (symbols g x u v) w + g x v (symbols g x u w) := by
  have hi := hp.self_of_nhds
  rw [hi.symm v (symbols g x u w),identity hi,identity hi,
    differential_symmetric hg hp u w v]
  ring

end Geometry.Tensor
end
end PolarHeat
