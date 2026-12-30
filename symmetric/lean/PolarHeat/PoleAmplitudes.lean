/-
Smooth amplitudes for the local trial, cutoff collar and last transport coefficient.
-/
import PolarHeat.PoleForcing

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real
namespace Pole
variable {Z : E × E → E} {A B : ℝ × E × E → ℝ}
    {w a v : E} {t : ℝ} {n : ℕ}

variable [FiniteDimensional ℝ E] {g : E → E → Form E} {χ : E → ℝ}
    (hz : ContDiff ℝ ∞ Z) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (h : ∀ p, Normalized (g p)) (hc : ContDiff ℝ ∞ χ)

section
def mainTerm (Z : E × E → E) (g : E → E → Form E) (χ : E → ℝ) (n : ℕ) (q : ℝ × E × E) :=
  χ (Z q.2) * approx (g q.2.1) n q.1 (Z q.2)

def rim (Z : E × E → E) (g : E → E → Form E) (χ : E → ℝ) (n : ℕ) (q : ℝ × E × E) :=
  fringe (g q.2.1) χ n q.1 (Z q.2)

def lastTerm (Z : E × E → E) (g : E → E → Form E) (χ : E → ℝ) (n : ℕ) (q : ℝ × E × E) :=
  -(χ (Z q.2) * delta (g q.2.1) (coeff (g q.2.1) n) (Z q.2))
end

include hz hg h hc
theorem main_smooth (n : ℕ) : ContDiff ℝ ∞ (mainTerm Z g χ n) :=
  (hc.comp (hz.comp contDiff_snd)).mul ((Family.series hg h n).comp
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (hz.comp contDiff_snd))))

theorem rim_smooth (n : ℕ) : ContDiff ℝ ∞ (rim Z g χ n) :=
  (Family.collar hg h hc n).comp (contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk (hz.comp contDiff_snd)))

theorem last_smooth (n : ℕ) : ContDiff ℝ ∞ (lastTerm Z g χ n) :=
  ((hc.comp (hz.comp contDiff_snd)).mul
    ((Family.laplace hg h (f := fun p => coeff (g p) n) (Family.coefficients hg h n)).comp
    ((contDiff_fst.comp contDiff_snd).prodMk (hz.comp contDiff_snd)))).neg

end Pole
end
end PolarHeat.Geometry
