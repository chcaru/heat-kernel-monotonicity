/-
The geodesic spray has the canonical square-zero linearization at zero velocity.
-/
import PolarHeat.VelocityEven
import PolarHeat.SprayRegular

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}


def restMap : E × E →L[ℝ] E × E := (ContinuousLinearMap.snd ℝ E E).prod 0

section
omit [FiniteDimensional ℝ E]

@[simp] lemma acceleration_zero (g : E → Form E) (x : E) : acceleration g (x,0) = 0 := by
  simp [acceleration,correction,force]

lemma acceleration_even (g : E → Form E) (x v : E) :
    acceleration g (x,-v) = acceleration g (x,v) := by
  have hn (L : Form E) : (-L).flip = -L.flip := rfl
  simp [acceleration,correction,force,hn]

@[simp] lemma spray_zero (g : E → Form E) (x : E) : spray g (x,0) = 0 := by
  simp [spray]

lemma rest_nil (z : E × E) : restMap (restMap z) = 0 := rfl

end

lemma spray_deriv (h : ContDiffAt ℝ ∞ g x) (p : Positive (g x)) :
    HasFDerivAt (spray g) restMap (x,0) := by
  have hd := (acceleration_smooth (z := (x,0)) h p).differentiableAt (by simp)
  exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.prodMk
    (even_deriv hd (acceleration_zero g) (acceleration_even g x))

lemma spray_projection (h : ContDiffAt ℝ ∞ g z.1) (p : Positive (g z.1)) (w : E × E) :
    (fderiv ℝ (spray g) z w).1 = w.2 := by
  have hd := ((spray_smooth h p).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hd.fst.unique (ContinuousLinearMap.snd ℝ E E).hasFDerivAt) w

end
end PolarHeat.Geometry
