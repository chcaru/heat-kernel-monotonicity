/-
Coordinate invariance of the curvature expression, by cancellation of the inhomogeneous terms.
-/
import PolarHeat.DerivativeChange
import PolarHeat.NormalCurvature

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable (hg : ContDiffAt ℝ ∞ g x)
    (hh : ∀ᶠ y in 𝓝 (φ x), ContDiffAt ℝ ∞ h y ∧ Positive (h y))
    (hs : ContDiffAt ℝ ∞ φ x)
    (r : ∀ᶠ y in 𝓝 x, Positive (g y) ∧ Pull g h φ y)
include hg hh hs r

set_option maxHeartbeats 900000 in
theorem curvature_change (u v w : E) :
    fderiv ℝ φ x (curvature g x u v w) =
      curvature h (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) (fderiv ℝ φ x w) := by
  obtain ⟨p,q⟩ := r.self_of_nhds
  have he (u v : E) := eq_sub_of_add_eq
    (sub_eq_iff_eq_add.mp (derivative_change hg hh hs r u v w))
  have ha (u v w : F) : symbols h (φ x) u (v+w) =
      symbols h (φ x) u v + symbols h (φ x) u w :=
    map_add (coefficients h (φ x) u) v w
  have hi := (hs.of_le (m:=2) (by decide)).isSymmSndFDerivAt (by simp)
  rw [curvature,curvature,map_sub,map_add,map_sub,he,he v u,
    change p q,change p q,change p q,change p q,ha,ha,
    (third hs u v w).2,hi u v]
  abel

end Geometry.Tensor
end
end PolarHeat
