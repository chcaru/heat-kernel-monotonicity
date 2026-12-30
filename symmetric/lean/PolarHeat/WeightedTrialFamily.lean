/-
A single time power extends the moving cutoff trial through zero with arbitrary prescribed finite regularity.
-/
import PolarHeat.SmoothForcing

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

include hg h in
theorem weighted_trial (c : Truncation χ) {n m : ℕ} (hn : 2 * (m:ℝ) < -halfDim E + n) :
    ContDiff ℝ m (fun q : ℝ × E × E => if 0 < q.1 then
      q.1^n * cutoff (g q.2.1) χ n q.1 q.2.2 else 0) := by
  have hd : ContDiff ℝ m (Damp.value (phase (E := E)) (-halfDim E + n)) :=
    contDiff_iff_contDiffAt.mpr fun _ => Damp.smooth phase_smooth nonnegative m (Or.inl hn)
  have he := ((c.smooth.comp (contDiff_snd.comp (contDiff_snd (E := ℝ) (F := E × E)))).mul
    (series hg h n)).of_le (show (m:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  convert! hd.mul he using 1
  funext q
  dsimp only [Function.comp_apply]
  rw [Damp.value]
  split
  · rename_i ht
    rw [cutoff,kernelSum,leader,phase,rpow_add ht,rpow_natCast,
      show -1/q.1 * heatPhase q.2.2 = -heatPhase q.2.2 / q.1 by ring]
    ring
  rw [zero_mul]

end Family
end
end PolarHeat.Geometry
