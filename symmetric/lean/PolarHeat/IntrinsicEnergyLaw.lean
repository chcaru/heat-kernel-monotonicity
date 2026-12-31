/-
The energy balance on a restricted flat for the intrinsic heat kernel, in arbitrary orthonormal simplex coordinates.
-/
import PolarHeat.IntrinsicSimplex
import PolarHeat.ClippedEnergyOrder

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

variable [MeasurableSpace V] [BorelSpace V]

theorem Restricted.energy (c : Ordered.Coordinates m V)
    (h : Ordered.Conditions c Λ (jac Q (fun i => Module.finrank ℝ (q.J.root i)))
      (fun t x => K t (q.expo 0) (q.expo (q.J.axis x)))) :
    let n := fun i => Module.finrank ℝ (q.J.root i)
    let G := fun t x => K t (q.expo 0) (q.expo (q.J.axis x))
    (∀ t, 0 < t → Chamber.Law c Q n G t) ∧
    AntitoneOn (fun t => Chamber.energy c Q n (G t)) (Set.Ioi (0:ℝ)) := by
  haveI := s.compact
  haveI := k.volume.1
  obtain ⟨g,hp,hx,hg,-,d⟩ := q.presentation s
  obtain ⟨p⟩ := s.resolved k
  have he : (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) = onFlat g.T K := by
    funext t x
    simp only [onFlat,hp,hx,Function.comp_apply]
  intro n G
  change G = onFlat g.T K at he
  change Ordered.Conditions c Λ (jac Q n) G at h
  rw [he] at h ⊢
  exact Chamber.energy_on_simplex q.J.rank hg.central (joint (p.spectrum g.D))
    (d k).polar.normal (d k).polar.equation h

end
end PolarHeat.Riemann
