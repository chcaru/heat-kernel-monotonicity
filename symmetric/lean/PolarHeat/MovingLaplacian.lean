/-
The vertical scalar Laplacian sends jointly smooth functions to jointly smooth functions.
-/
import PolarHeat.MovingIntegral
import PolarHeat.HeatCoefficients


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Real
namespace Family

variable {g : E → E → Form E} {f : E → E → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (h : ∀ p, Normalized (g p))

include hg h

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 130000 in
theorem laplace (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun q : E × E => delta (g q.1) (f q.1) q.2) := by
  have hd := vertical hf
  have hh := vertical (f := fun p => fderiv ℝ (f p)) hd
  have hj := vertical hg
  rw [contDiff_iff_contDiffAt]
  intro q
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (g q.1 q.2) :=
    ((h q.1).positive q.2).invertible.contDiffAt_map_inverse
  have hv := hi.comp q hg.contDiffAt
  have ha := hv.clm_apply hd.contDiffAt
  unfold delta pair
  refine ContDiffAt.sum fun i _ => ?_
  simp only [cov_apply,second]
  have hb := hv.clm_apply (contDiffAt_const (c := innerSL ℝ (stdOrthonormalBasis ℝ E i)))
  have he : ContDiffAt ℝ ∞ (fun _ : E × E => stdOrthonormalBasis ℝ E i) q := contDiffAt_const
  have h₁ := ((hj.contDiffAt.clm_apply he).clm_apply hb).clm_apply ha
  have h₂ := ((hj.contDiffAt.clm_apply ha).clm_apply he).clm_apply hb
  exact ((hh.contDiffAt.clm_apply he).clm_apply hb).sub (h₁.sub (contDiffAt_const.mul h₂))
end Family
end
end PolarHeat.Geometry
