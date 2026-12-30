/-
The local integral lemma on the whole flat of a simply connected compact symmetric manifold.
-/
import PolarHeat.WholeHeatComparison
import PolarHeat.WholeGaussianDefect
import PolarHeat.ManifoldIncidentHeat
import PolarHeat.GaugeDensity
import PolarHeat.ConjugateAllWalls
import PolarHeat.IntrinsicCorootIff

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

open Stratum

theorem Restricted.whole_face [MeasurableSpace V] [BorelSpace V] (hs : SimplyConnectedSpace X)
    (a d : V) (he : Line Q a d) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    ∃ m : LocalData Q G a d,
      (∀ᶠ x in 𝓝 (0:V), Harmonic.jac Q (fun i => mult (Q i)) (a+x) =
        π^(height Q Finset.univ) * m.a.h x ^ 2 * whole Q a x) ∧
      (∀ᶠ x in 𝓝 (0:V), ∀ t, 0 < t → HasDerivAt (fun u => m.a.U G u x)
        (L₀ Q a (m.a.U G t) x + m.a.potential x * m.a.U G t x) t) ∧
      0 < wholeMass Q a ∧
      (∀ u, 0 < u → ∀ r,
        (∫ x, whole Q a x * gaussian Q a d u r x) = 1 ∧
        ∀ x, HasDerivAt (fun t => gaussian Q a d t r x) (L₀ Q a (gaussian Q a d u r) x) u ∧
          let f := fun t z => gaussian Q a d t r z * m.a.B d t r z
          HasDerivAt (fun t => f t x)
            (L₀ Q a (f u) x + m.a.potential x * f u x -
              u^2 * gaussian Q a d u r x * m.a.rest d (r,x)) u) ∧
      (∀ᶠ r in 𝓝 (0:ℝ), ∀ t, 0 < t →
        Tendsto (fun u => m.full t u r) (𝓝[>] 0) (𝓝 (m.a.U G t (r • d)))) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ),
        RelativeError (fun t r => P Q a d t r * m.a.U G t (r • d))
          (fun t r => P Q a d t r * m.full t (ε*t) r) := by
  intro G
  have h := q.star_flow s k ((q.simply_iff s).mp hs)
  have ha := q.affine_heat s k a
  letI := q.finite_incident s a
  obtain ⟨m⟩ := localize h he
  refine ⟨m,m.a.density h,m.a.equation_all h ha,whole_mass_pos h he,fun u hu r =>
    ⟨normalized_gaussian h he hu r,fun x => ⟨gaussian_all h.central he r hu x,
      m.a.gaussian_defect h.central h.weyl he r hu x⟩⟩,?_,m.relative_error ha⟩
  filter_upwards [m.cutoff_on_line] with r hr
  intro t ht
  simpa only [hr,one_mul] using! m.full_limit ha ht r
end
end PolarHeat.Riemann
