/-
The cutoff trial and its collar term are smooth in both the pole parameter and the exponential vector.
-/
import PolarHeat.MovingSeries
import PolarHeat.CutoffSupport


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

variable {χ : E → ℝ}
include hg h

theorem spatial (n : ℕ) : ContDiff ℝ ∞
    (fun q : ℝ × (E × E) => fderiv ℝ (approx (g q.2.1) n q.1) q.2.2) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry (fun q : ℝ × (E × E) => approx (g q.2.1) n q.1)) :=
    (series hg h n).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))
  exact hh.fderiv (contDiff_snd.comp contDiff_snd) (by simp)

theorem raised (hc : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞
    (fun q : E × E => (g q.1 q.2).inverse (fderiv ℝ χ q.2)) := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (g q.1 q.2) :=
    ((h q.1).positive q.2).invertible.contDiffAt_map_inverse
  exact (hi.comp q hg.contDiffAt).clm_apply
    (((hc.fderiv_right (m := ∞) (by simp)).comp contDiff_snd).contDiffAt)

theorem collar (hc : ContDiff ℝ ∞ χ) (n : ℕ) : ContDiff ℝ ∞
    (fun q : ℝ × (E × E) => fringe (g q.2.1) χ n q.1 q.2.2) := by
  have ha := series hg h n
  have hb : ContDiff ℝ ∞ (fun q : E × E => fderiv ℝ χ q.2 q.2) :=
    ((hc.fderiv_right (m := ∞) (by simp)).comp contDiff_snd).clm_apply contDiff_snd
  have hd := laplace hg h (f := fun _ => χ) (hc.comp contDiff_snd)
  exact (ha.mul (hb.comp contDiff_snd)).sub (contDiff_fst.mul
    ((ha.mul (hd.comp contDiff_snd)).add
    (contDiff_const.mul ((spatial hg h n).clm_apply ((raised hg h hc).comp contDiff_snd)))))

theorem truncate (hc : ContDiff ℝ ∞ χ) (n : ℕ) (t : ℝ) : ContDiff ℝ ∞
    (fun q : E × E => cutoff (g q.1) χ n t q.2) :=
  (hc.comp contDiff_snd).mul (((leader_space t).comp contDiff_snd).mul
    ((series hg h n).comp (contDiff_const.prodMk contDiff_id)))
end Family
end
end PolarHeat.Geometry
