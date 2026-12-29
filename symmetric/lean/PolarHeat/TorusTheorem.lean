/-
Classical heat on an arbitrary Riemannian lattice quotient and its classification.
-/
import PolarHeat.TorusClassical
import PolarHeat.TorusRealization
import PolarHeat.PaperClaims
import PolarHeat.FlatGeodesic
import PolarHeat.HeatIdentify

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


variable [ChartedSpace E (Flat L)] {e g : OpenPartialHomeomorph (Flat L) E}
    {p : Flat L} {v : E}

namespace Atlas

variable [IsManifold 𝓘(ℝ,E) ∞ (Flat L)]

variable [FiniteDimensional ℝ E] [IsZLattice ℝ L]

theorem fundamental (h : Atlas L) :
    letI := h.tensor
    letI : MeasurableSpace (Flat L) := borel (Flat L)
    ∃ (μ : Measure (Flat L)) (K : ℝ → Flat L → Flat L → ℝ),
      HeatKernel E μ K ∧ Canonical K := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨n,b,rfl⟩ := basis_of_periods L
  letI := borel (Flat (periods b))
  letI : BorelSpace (Flat (periods b)) := ⟨rfl⟩
  letI := h.tensor
  exact ⟨FlatLaw.law b,FlatLaw.heat b,classical b h,FlatLaw.intrinsic b⟩

/-- Every classical heat kernel agrees with the intrinsic metric construction.
The agreement concerns all positive times. -/
theorem canonical_heat (h : Atlas L) :
    letI := h.tensor
    ForHeat E (Flat L) Canonical := by
  letI := h.tensor
  letI := borel (Flat L)
  letI : BorelSpace (Flat L) := ⟨rfl⟩
  haveI := FlatLaw.compact L
  obtain ⟨μ,K,hk,hc⟩ := h.fundamental
  refine ⟨⟨μ,K,hk⟩,?_⟩
  intro ν F hf
  have he := (hf.identify hk).2
  obtain ⟨hp,η,hη,ho,hu,hl⟩ := hc
  exact ⟨fun t ht => (he t ht).symm ▸ hp t ht,η,hη,ho,hu,fun t ht =>
    (he t ht).symm ▸ hl t ht⟩

/-- Theorem 1.3 in the quotient atlas of every full Euclidean lattice. -/
theorem classification (h : Atlas L) :
    letI := h.tensor
    ForHeat E (Flat L) (fun K => Equivalent K (FlatList L) ∧
      (¬FlatList L → {t | Good K t}.Finite ∧ FixedRise K)) := by
  letI := h.tensor
  obtain ⟨he,hk⟩ := h.canonical_heat
  exact ⟨he,fun μ K k => (flat_metric L).2 K (hk μ K k)⟩

end Atlas

/-- Unconditional existence and classification for the Riemannian
quotient. This includes all solution kernels of this realization. -/
theorem quotient [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ (_ : ChartedSpace E (Flat L))
      (_ : RiemannianBundle (fun x : Flat L => TangentSpace 𝓘(ℝ, E) x)),
      Symmetric E (Flat L) ∧
      ForHeat E (Flat L) (fun K => Equivalent K (FlatList L) ∧
        (¬FlatList L → {t | Good K t}.Finite ∧ FixedRise K)) := by
  obtain ⟨c,h⟩ := atlas_exists L
  letI := h.smooth
  exact ⟨c,h.tensor,h.symmetric,h.classification⟩

end
end PolarHeat.Riemann.Torus
