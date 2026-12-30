/-
The distant value bound used with a compact cover comes from the ordinary heat estimate at the geometric distance.
-/
import PolarHeat.BisectorTail
import PolarHeat.SheetAnalysis

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

open MeasureTheory
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {k : ℝ → Y → Y → ℝ}
    {M : LocalFlats Y Q} {o : Y} {F : V → Y}

theorem distant (h : SheetEstimates M μ k weight o F)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), |weight t| ≤ 1) :
    Distant Q weight (fun t v => k t o (F v)) := by
  intro x w u hu
  have ha := ((h.upper x 0 w).far (hu.trans_eq (h.value x 0 w).symm) hs).1
  simpa only [pathIn,zero_smul,add_zero] using ha

end Bisector
end
end PolarHeat
