/-
Proposition 9 with an explicit early rising geodesic on every counterfactual larger quotient.
-/
import PolarHeat.CoupledPosition
import PolarHeat.CutFinite
import PolarHeat.CutRise

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Deck
variable {z v : V}
include q

open Real Geometry Module

variable {H : Submodule ℤ V} {i j : ι} {ξ : V}

theorem Restricted.coupled_cut (hf : curved Q = ⊤)
    (hn : Λ ≠ singlesAndPairs Q Λ) :
    {t | Good K t}.Finite ∧
    ∃ z, Outside Λ (singlesAndPairs Q Λ) z ∧
    ∃ i, Longest Q z i ∧ Deck.Location Q Λ (singlesAndPairs Q Λ) z i ∧
      let ξ := Deck.part Q z i
      let x := cutPoint z ξ
      let γ := fun u : ℝ => q.expo (q.J.axis (u • (x-z)))
      Geodesic ‖x-z‖ γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u => K t (γ 0) (γ u)) d 1 := by
  haveI := s.compact
  obtain ⟨g,_,_,hc,_⟩ := q.presentation s
  haveI := g.discrete
  have p := hc.central
  obtain ⟨z,hz⟩ := outside_exists equal_sub (fun h => hn (le_antisymm h equal_sub))
  obtain ⟨i,hi,hl⟩ := Coupling.selection hz hf p g.weyl
  have hq := compact_sub p
  exact ⟨q.cut_finite s k hz hq hi.1 hl,z,hz,i,hi,
    hi.location p g.weyl hz (le_sup_left.trans hq) hl,q.cut_rise s k hz hq hi.1 hl⟩
end
end PolarHeat.Riemann
