/-
The energy law for actual evolutions of arbitrary continuous distance data on any simplex passing the geometric panel tests.
-/
import PolarHeat.EvolvingBumps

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

open Harmonic
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

variable [MeasurableSpace V] [BorelSpace V] {a : ℝ → ℝ}
    (c : Ordered.Coordinates m V)

theorem Restricted.radial_energy (p : PanelTests c.axes Λ Q) (ha : Continuous a) :
    let G := fun t => action μ K (radialAt (q.expo 0) a) t ∘ (q.expo ∘ q.J.axis)
    let n := fun i => Module.finrank ℝ (q.J.root i)
    (∀ t, 0 < t → Chamber.Law c Q n G t) ∧
    AntitoneOn (fun t => Chamber.energy c Q n (G t)) (Set.Ioi (0:ℝ)) := by
  intro G n
  obtain ⟨B⟩ := s.reflections
  obtain ⟨hs,_,hn,hf⟩ := q.evolution s k B.point
    (ha.comp (continuous_const.dist continuous_id)) (radial_invariant B.s (q.expo 0) a)
  have he : Equation (PolarHeat.panels c.axes) Q G := by
    refine ⟨fun i x hx => q.simple.free (p.free x hx) i,hn,?_,
      fun t ht x hx => hf t ht x (q.simple.free (p.free x hx))⟩
    intro t ht w hw v
    have h := p.allowed w hw
    have h₀ : w.linear * w.linear = 1 := by
      ext y
      exact w.invol y
    exact q.radial_mirror s k ha h
      (ClassicalType.mass_extra q.simple q.J.rank (p.invariant w hw) h₀ h.2) ht v
  have hh (t) (ht : 0 < t) := Chamber.positive_time q.J.rank he hs
    (fun x hx => mixed_mass (p.mixed x ((c.inside_iff x).mp hx))) ht
  exact ⟨hh,Chamber.order hh⟩

end
end PolarHeat.Riemann
