/-
Any finite regularity of the extended defect can be achieved by taking sufficiently many terms.
-/
import PolarHeat.ExtendedForcing
import PolarHeat.CutoffBounds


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

theorem regular_forcing (c : Truncation χ) {n m : ℕ} (hn : 2 * (m:ℝ) < -halfDim E + n) :
    ContDiff ℝ m (extended g χ n) := by
  have hm : (m:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [contDiff_iff_contDiffAt]
  intro q
  simp_rw [show extended g χ n = _ from funext (formula g χ n)]
  apply ContDiffAt.sub
  · by_cases he : q.2.2 = 0
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      have hs : Tendsto (fun v : ℝ × (E × E) => v.2.2) (𝓝 q) (𝓝 (0:E)) := by
        rw [← he]
        exact continuousAt_snd.tendsto.comp continuousAt_snd.tendsto
      filter_upwards [hs.eventually c.near.eventually_nhds] with v hv
      rw [fringe_vanish hv,mul_zero]
    have hp : 0 < phase q.2 := by
      rw [phase,heatPhase_eq]
      exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr he)) (by norm_num)
    exact (Damp.smooth phase_smooth nonnegative m (Or.inr hp)).mul
      ((collar hg h c.smooth n).of_le hm).contDiffAt
  have hd := laplace hg h (f := fun p => coeff (g p) n) (coefficients hg h n)
  exact (Damp.smooth phase_smooth nonnegative m (Or.inl hn)).mul
    ((((c.smooth.comp contDiff_snd).mul hd).comp contDiff_snd).of_le hm).contDiffAt
end Family
end
end PolarHeat.Geometry
