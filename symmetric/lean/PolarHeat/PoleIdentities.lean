/-
Two exact identities for the spatial variation of a moving heat parametrix.
-/
import PolarHeat.PoleAmplitudes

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

include hz hg h hc
theorem cutoff_deriv (w a v : E) (t : ℝ) (n : ℕ) :
    fderiv ℝ (fun p => cutoff (g p) χ n t (Z (p,w))) a v +
      speed Z a v w * cutoff (g a) χ n t (Z (a,w)) / t =
    leader t (Z (a,w)) * rate v (mainTerm Z g χ n) (t,a,w) := by
  have hi (p : E) : cutoff (g p) χ n t (Z (p,w)) =
      leader t (Z (p,w)) * mainTerm Z g χ n (t,p,w) := by
    rw [cutoff,kernelSum,mainTerm];ring
  simp_rw [hi]
  rw [product hz (main_smooth hz hg h hc n)]
  ring

theorem defect_deriv (w a v : E) (ht : 0 < t) (n : ℕ) :
    fderiv ℝ (fun p => defectTerm (g p) χ n t (Z (p,w))) a v =
    leader t (Z (a,w)) / t^2 * (shift Z v (rim Z g χ n) (t,a,w) +
      t^(n+1) * shift Z v (lastTerm Z g χ n) (t,a,w)) := by
  have hi (p : E) : defectTerm (g p) χ n t (Z (p,w)) =
      t⁻¹ * (leader t (Z (p,w)) * rim Z g χ n (t,p,w)) +
      t^n * (leader t (Z (p,w)) * lastTerm Z g χ n (t,p,w)) := by
    rw [defectTerm,rim,lastTerm];ring
  simp_rw [hi]
  exact combined hz (rim_smooth hz hg h hc n) (last_smooth hz hg h hc n) w a v ht n

end Pole
end
end PolarHeat.Geometry
