/-
Separate the pole derivative of the Gaussian from that of its amplitude.
-/
import PolarHeat.PoleRates

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real
namespace Pole
variable {Z : E × E → E} {A B : ℝ × E × E → ℝ}
    {w a v : E} {t : ℝ} {n : ℕ}

theorem leading (hz : ContDiff ℝ ∞ Z) (w a v : E) (t : ℝ) :
    fderiv ℝ (fun p => leader t (Z (p,w))) a v =
      leader t (Z (a,w)) * (-1/t) * speed Z a v w := by
  have hh := ((heatPhase_smooth.comp (hz.comp
    (contDiff_id.prodMk (contDiff_const (c := w))))).differentiable (by simp)) a
  change DifferentiableAt ℝ (fun p => heatPhase (Z (p,w))) a at hh
  unfold leader speed
  rw [fderiv_const_mul ((hh.const_mul (-1/t)).exp),first_exp (hh.const_mul _),
    fderiv_const_mul hh]
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

theorem product (hz : ContDiff ℝ ∞ Z) (ha : ContDiff ℝ ∞ A)
    (w a v : E) (t : ℝ) :
    fderiv ℝ (fun p => leader t (Z (p,w)) * A (t,p,w)) a v =
      leader t (Z (a,w)) * (rate v A (t,a,w) - speed Z a v w * A (t,a,w) / t) := by
  have hh : DifferentiableAt ℝ (fun p => leader t (Z (p,w))) a :=
    ((leader_space t).comp (hz.comp (contDiff_id.prodMk contDiff_const))).differentiable
      (by simp) a
  rw [fderiv_fun_mul hh (slice ha t w a)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    leading hz,rate]
  ring

end Pole
end
end PolarHeat.Geometry
