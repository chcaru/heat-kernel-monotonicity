/-
Smoothness of the full bilinear field, with both vector arguments allowed to vary.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import PolarHeat.BilinearSymbols
import PolarHeat.SymbolsSmooth

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem coefficients_smooth (r : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ Positive (g y)) :
    ContDiffAt ℝ ∞ (coefficients g) x := by
  obtain ⟨s,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp r
  have ha : ContDiffOn ℝ ∞ (coefficients g) s := by
    rw [contDiffOn_clm_apply]
    intro u
    rw [contDiffOn_clm_apply]
    intro v y hy
    have hb : ContDiffAt ℝ ∞ g y ∧ Positive (g y) := hs hy
    exact (smooth_symbols (p:=id) (v:=fun _ => u) (w:=fun _ => v) hb.1 hb.2
      contDiffAt_id contDiffAt_const contDiffAt_const).contDiffWithinAt
  exact ha.contDiffAt (ho.mem_nhds hx)

end Geometry.Tensor
end
end PolarHeat
