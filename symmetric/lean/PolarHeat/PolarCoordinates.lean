/-
At every pole of a compact globally symmetric manifold construct all polar metric, period and differential data from the intrinsic geometry.
-/
import PolarHeat.RealizedMetricRoots
import PolarHeat.IntrinsicExponential

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]

variable {L : Submodule ℤ V} {R : ι → Factor V}

/-- Agreement of metric polar coordinates with the differential, tangent
norm, periods and initial identification of the Riemannian exponential. -/
structure Coordinates (g : MetricRoots X R L) : Prop where
  central : CentralForm R L
  smooth : ContMDiff 𝓘(ℝ,g.D.J.E) 𝓘(ℝ,E) ∞ g.D.endpoint
  initial : ∃ A : g.D.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (g.D.endpoint 0),
    ∀ w, mfderiv 𝓘(ℝ,g.D.J.E) 𝓘(ℝ,E) g.D.endpoint 0 w = A w
  rays : ∀ w, Geodesic ‖w‖ (fun t => g.D.endpoint (t • w))
  periods : ∀ v, g.D.endpoint (g.D.J.axis v) = g.D.endpoint 0 ↔ v ∈ L
  jacobi : ∀ v : V, ∀ w : g.D.J.E,
    ‖mfderiv 𝓘(ℝ,g.D.J.E) 𝓘(ℝ,E) g.D.endpoint (g.D.J.axis v) w‖^2 = g.D.J.form v w

variable {E}

def Coordinates.restricted {g : MetricRoots X R L} (h : Coordinates E g) :
    Restricted E X R L where
  simple := h.central.toSimple
  nonzero := h.central.nonzero
  J := g.D.J
  expo := g.D.endpoint
  smooth := h.smooth
  initial := h.initial
  rays := h.rays
  periods := h.periods
  jacobi := h.jacobi

/-- Polar data exist at any prescribed pole. No root system, cut locus,
restricted coordinates or compact group is supplied as an input. -/
theorem Symmetric.metric_roots (s : Symmetric E X) (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (Q : J → Factor W) (Λ : Submodule ℤ W) (g : MetricRoots X Q Λ),
      g.T.pole = x ∧ Coordinates E g := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨A⟩ := s.reflections
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  let M := A.pair h x
  obtain ⟨F,-,hf⟩ := M.flat_through 0
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  let D := A.restricted h x hf
  exact ⟨F,inferInstance,inferInstance,inferInstance,M.Root F,inferInstance,M.roots hf,
    M.periods hf,A.metricRoots h x hf,rfl,A.central h x hf,D.smooth,D.initial,
    D.rays,D.periods,D.jacobi⟩

end
end PolarHeat.Riemann
