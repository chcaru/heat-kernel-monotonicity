/-
The normalized first face coefficient is smooth on a whole open interval, for each allowed contraction.
-/
import PolarHeat.ContractedSmoothness

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

open MeasureTheory
variable [FiniteDimensional ℝ V] {ε : ℝ}

variable [MeasurableSpace V] [BorelSpace V]

theorem LocalData.smooth_coefficient (A : ProductGerm R q) (B : WallGerm R q ε)
    (m : LocalData R G q d) (hp : 0 < ε) (hl : ε < 1) :
    ∀ᶠ u in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (m.coefficient A B) u := by
  have ha := A.ratio_smooth m.flow d
  have hb := A.drift_smooth d
  have hm : ContDiff ℝ ∞ (fun s => m.motion (ε,s)) :=
    m.motion_smooth.comp (contDiff_const.prodMk contDiff_id)
  filter_upwards [m.line.inner_smooth m.flow hp hl] with u hu
  exact ((((contDiffAt_const.mul hu).add (contDiffAt_const.mul hm.contDiffAt)).add
    (contDiffAt_const.mul ha.contDiffAt)).add contDiffAt_const).sub hb.contDiffAt

end
end PolarHeat.Stratum
