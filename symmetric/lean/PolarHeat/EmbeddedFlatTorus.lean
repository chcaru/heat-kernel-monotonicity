/-
Every maximal tangent subspace exponentiates to an embedded flat torus with its intrinsic metric.
-/
import PolarHeat.AxisPeriods
import PolarHeat.FlatDescentTensor
import PolarHeat.EmbedFromPeriods

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

open Metric Set

attribute [local instance] tangentFinite

variable (s : Symmetric E X)
include s

theorem Symmetric.exponential_torus (x : X)
    (F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)) (hf : FlatAxes E x F.subtypeₗᵢ) :
    ∃ (L : Submodule ℤ F) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (_ : ChartedSpace F (Flat L))
      (_ : RiemannianBundle (fun z : Flat L => TangentSpace 𝓘(ℝ,F) z))
      (g : Flat L → X), Symmetric F (Flat L) ∧
      (∀ v : F, v ∈ L ↔ Endpoint E x v x) ∧
      (∀ v : F, Endpoint E x v (g (proj L v))) ∧ range g = axisImage E x F ∧
      Isometry g ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ g ∧
      ∀ z, ∀ u v : TangentSpace 𝓘(ℝ,F) z,
        ⟪mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) g z u,mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) g z v⟫ = ⟪u,v⟫ := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨L,hd,hl,ha,hb,hc⟩ := R.axis_periods h x F hf
  obtain ⟨g,hg,he,hr⟩ := factor_image hb
  obtain ⟨c,hu⟩ := Torus.atlas_exists L
  letI := hu.smooth
  have hh : FlatMap (g ∘ proj L) := (show g ∘ proj L = _ from funext he).symm ▸ hc
  have hi := s.immersion.mp hh
  exact ⟨L,hd,hl,c,hu.tensor,g,hu.symmetric,ha,fun v => (R.endpoint h x v).mpr (he v),
    hr.trans (R.image_eq h x F).symm,hg,hu.descend hi.1,hu.descend_tensor hi⟩

end
end PolarHeat.Riemann
