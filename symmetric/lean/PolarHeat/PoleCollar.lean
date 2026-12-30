/-
The differentiated collar term still vanishes identically near the moving pole.
-/
import PolarHeat.PoleIdentities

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

include hz in
theorem rim_zero (g : E → E → Form E) (c : Truncation χ) (a v : E) (n : ℕ) :
    ∀ᶠ z in 𝓝 (0:E), ∀ w, Z (a,w) = z → ∀ t,
      shift Z v (rim Z g χ n) (t,a,w) = 0 := by
  filter_upwards [c.near.eventually_nhds] with z hz' w hw t
  have he : (fun p => rim Z g χ n (t,p,w)) =ᶠ[𝓝 a] fun _ => 0 := by
    rw [← hw] at hz'
    filter_upwards [(hz.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (Filter.Eventually.eventually_nhds hz')] with p hp
    exact fringe_vanish hp
  rw [shift,rate]
  simp only [he.fderiv_eq,he.self_of_nhds]
  simp

end Pole
end
end PolarHeat.Geometry
