/-
The phase and amplitude derivatives for a varying pole in moving normal coordinates.
-/
import PolarHeat.AmplitudeStep
import PolarHeat.MovingCutoff

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real
namespace Pole
variable {Z : E × E → E} {A B : ℝ × E × E → ℝ}
    {w a v : E} {t : ℝ} {n : ℕ}

def rate (v : E) (A : ℝ × E × E → ℝ) (q : ℝ × E × E) :=
  fderiv ℝ (fun p => A (q.1,p,q.2.2)) q.2.1 v

theorem rate_smooth (ha : ContDiff ℝ ∞ A) (v : E) : ContDiff ℝ ∞ (rate v A) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry
      (fun q : ℝ × E × E => fun p => A (q.1,p,q.2.2))) :=
    ha.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
  exact (hh.fderiv (contDiff_fst.comp contDiff_snd) (by simp)).clm_apply contDiff_const

theorem slice (ha : ContDiff ℝ ∞ A) (t : ℝ) (w : E) :
    Differentiable ℝ (fun p => A (t,p,w)) :=
  (ha.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable (by simp)

def speed (Z : E × E → E) (a v w : E) :=
  fderiv ℝ (fun p => heatPhase (Z (p,w))) a v

theorem speed_smooth (hz : ContDiff ℝ ∞ Z) (a v : E) :
    ContDiff ℝ ∞ (speed Z a v) :=
  (rate_smooth (heatPhase_smooth.comp (hz.comp contDiff_snd)) v).comp
    ((contDiff_const (c := (0:ℝ))).prodMk (contDiff_const.prodMk contDiff_id))

def shift (Z : E × E → E) (v : E) (A : ℝ × E × E → ℝ) (q : ℝ × E × E) :=
  q.1 * rate v A q - speed Z q.2.1 v q.2.2 * A q

theorem shift_smooth (hz : ContDiff ℝ ∞ Z) (ha : ContDiff ℝ ∞ A) (v : E) :
    ContDiff ℝ ∞ (shift Z v A) := by
  have hh := rate_smooth (heatPhase_smooth.comp
    (hz.comp (contDiff_snd (E := ℝ)))) v
  exact (contDiff_fst.mul (rate_smooth ha v)).sub (hh.mul ha)

end Pole
end
end PolarHeat.Geometry
