/-
Smooth dependence of the scalar Laplacian on a smooth positive tensor.
-/
import PolarHeat.MetricContraction

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem delta_smooth (hg : ContDiffAt ℝ ∞ g x) (hp : Positive (g x))
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (delta g f) x := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (g x) :=
    hp.invertible.contDiffAt_map_inverse
  have hv := hi.comp x hg
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have hh := hd.fderiv_right (m := ∞) (by simp)
  have hj := hg.fderiv_right (m := ∞) (by simp)
  have ha := hv.clm_apply hd
  unfold delta pair
  refine ContDiffAt.sum fun i _ => ?_
  simp only [cov_apply,second]
  have hb := hv.clm_apply (contDiffAt_const (c := innerSL ℝ (stdOrthonormalBasis ℝ E i)))
  have he : ContDiffAt ℝ ∞ (fun _ : E => stdOrthonormalBasis ℝ E i) x := contDiffAt_const
  have h₁ := ((hj.clm_apply he).clm_apply hb).clm_apply ha
  have h₂ := ((hj.clm_apply ha).clm_apply he).clm_apply hb
  exact ((hh.clm_apply he).clm_apply hb).sub (h₁.sub (contDiffAt_const.mul h₂))

theorem delta_congr (g : E → Form E) (he : f =ᶠ[𝓝 x] u) :
    delta g f x = delta g u x := by
  rw [delta,delta,cov,cov,(he.fderiv (𝕜 := ℝ)).fderiv_eq,he.fderiv_eq]
end
end PolarHeat.Geometry
