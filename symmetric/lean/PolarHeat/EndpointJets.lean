/-
Arbitrary mixed spatial jets of a bilinear kernel in local smooth parameters.
-/
import PolarHeat.SmoothSections

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

/-- A directional jet in smooth local parameters. Taking the inverse
of a chart and coordinate directions recovers every partial derivative. -/
structure TestJet (E X : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MetricSpace X] [ChartedSpace E X] where
  point : E
  plot : E → X
  smooth : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ plot point
  order : ℕ
  directions : Fin order → E

namespace TestJet
variable (p q : TestJet E X) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def read (f : X → H) : H :=
  iteratedFDeriv ℝ p.order (f ∘ p.plot) p.point p.directions

def mixed (F : X → X → ℝ) := p.read (fun x => q.read (F x))

theorem map {f : X → H} (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ f)
    (L : H →L[ℝ] ℝ) : p.read (L ∘ f) = L (p.read f) := by
  have hc := contMDiffAt_iff_contDiffAt.mp ((h _).comp p.point p.smooth)
  rw [read,Function.comp_assoc,L.iteratedFDeriv_comp_left (i := p.order) hc (WithTop.coe_le_coe.mpr le_top)]
  rfl

theorem pair {f : X → H} (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ f)
    (T : H →L[ℝ] H) : p.mixed q (fun x y => ⟪f x,T (f y)⟫) = ⟪p.read f,T (q.read f)⟫ := by
  have he (x : X) : q.read (fun y => ⟪f x,T (f y)⟫) = ⟪T (q.read f),f x⟫ := by
    rw [real_inner_comm (f x)]
    exact q.map h ((innerSL ℝ (f x)).comp T)
  unfold mixed
  simp_rw [he]
  rw [real_inner_comm (T (q.read f))]
  exact p.map h (innerSL ℝ (T (q.read f)))
end TestJet
end
end PolarHeat.Riemann
