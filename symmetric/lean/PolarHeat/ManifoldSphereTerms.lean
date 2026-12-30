/-
Complete spectrum and a rising minimizing segment at each nearby point on one side of one third.
-/
import PolarHeat.ManifoldRisingRay
import PolarHeat.SphereAllLayers
import PolarHeat.EdgeOutward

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

include q
open Harmonic
variable {τ : Type} {D : Spectrum V τ} {x z : V}

open ClassicalType ClassicalType.Spheres
variable {n : ℕ} {r u : ℝ} {f : Fin (n+1) → V} {i j : Fin (n+1)}

theorem Restricted.sphere_terms (h : ClassicalType.Weights r 0 u f Q)
    (hu : 1 ≤ u) (hl : Λ = even f) (hn : 2 ≤ n)
    (hi : i ≠ 0) (hj : j ≠ 0) (he : i ≠ j) :
    ∃ (τ : Type) (D : Spectrum V τ),
      (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v) ∧
      Spheres.Formula r u f D ∧
      D.First (rate (ClassicalType.minimum n r 0 u)) ∧
      D.layer (rate (ClassicalType.minimum n r 0 u)) =
        quadraticTerm r u f + (if n = 2 ∧ u = 1 then linearTerm r u f else 0) ∧
      HasDerivAt (fun b : ℝ => D.layer (rate (ClassicalType.minimum n r 0 u))
        (f 0 + b • direction f i j)) (edgeSlope n u) (1/3:ℝ) ∧
      edgeSlope n u < 0 ∧
    ∀ᶠ b in 𝓝[<] (1/3:ℝ),
      let x := f 0 + b • direction f i j
      ∃ z ∈ ({0,f 0+f i,f 0+f j} : Set V), Nearest Λ x z ∧
        let γ := fun u : ℝ => q.expo (q.J.axis (u • (x-z)))
        Geodesic ‖x-z‖ γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
          ∀ᶠ t in atTop, ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u => K t (γ 0) (γ u)) d 1 := by
  subst Λ
  haveI := s.compact
  obtain ⟨g,_⟩ := q.presentation s
  haveI := g.discrete
  haveI := g.full
  obtain ⟨τ,D,d,h₀,hk⟩ := q.bands s k
  have h₁ : 0 < u := by linarith
  have p := all_layers h h₁ d h₀
  have hF := d.first h.attained.lower
  refine ⟨τ,D,hk,p,hF,p.first_layer h.positive hu hn,
    edge_derivative h.toChart hi hj he p hu hn,edgeSlope_neg h₁,?_⟩
  filter_upwards [edge_witness h.toChart hi hj he p hu hn hF] with b hb
  obtain ⟨z,hz,hc,hr⟩ := hb
  exact ⟨z,hz,hc,q.rising_ray s k d hk hc hr⟩
end
end PolarHeat.Riemann
