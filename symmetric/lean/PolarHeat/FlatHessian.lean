/-
Translate horizontal derivatives of both orders back to the maximal flat.
-/
import PolarHeat.AngularVariation
import PolarHeat.OrbitCharts
import PolarHeat.SecondRules

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {f : X → ℝ} (v : F)
include h

theorem centered_flat (f : X → ℝ) (y : F) :
    q.centered f v y = (f ∘ q.chart F) (v+y) := by
  rw [centered,Function.comp_apply,chart,Submodule.coe_add,
    q.translated (h.abelian _ v.2 _ y.2)]

variable (h₁ : ContDiff ℝ 2 (q.centered f v))
    (h₂ : ContDiff ℝ 2 (f ∘ q.chart F))
include h₁ h₂

theorem centered_first (y u : F) :
    fderiv ℝ (q.centered f v) y u = fderiv ℝ (f ∘ q.chart F) (v+y) u := by
  have ha := fixed_line (h₁.differentiable (by norm_num) y) (u:T)
  refine ha.unique ((fixed_line (h₂.differentiable (by norm_num) (v+y)) u).congr_of_eventuallyEq ?_)
  filter_upwards with t
  rw [add_assoc]
  exact q.centered_flat h v f (y+t • u)

theorem centered_second (u : F) :
    second (q.centered f v) 0 u u = second (f ∘ q.chart F) v u u := by
  refine (fixed_second h₁ 0 u u).unique ((fixed_second h₂ v u u).congr_of_eventuallyEq ?_)
  filter_upwards with t
  rw [zero_add]
  exact q.centered_first h v h₁ h₂ (t • u) u
end Orbit
end SymmetricPair
end
end PolarHeat
