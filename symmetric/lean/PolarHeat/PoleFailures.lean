/-
Failure for a single pole. Every bad time has a rising open interval and the same geodesic works for all large times in the two stated cases.
-/
import PolarHeat.PoleTimes
import PolarHeat.TorusClaim

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable {K : ℝ → X → X → ℝ}

variable {o : X} {P : Prop}

variable (s : Symmetric E X) (k : HeatKernel E μ K)
include s k

def LateRiseAt (K : ℝ → X → X → ℝ) (o : X) :=
  ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
    ∃ T > (0:ℝ), ∀ t ≥ T, ∀ᶠ u in 𝓝 (1:ℝ),
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t o (γ a)) d u

theorem Symmetric.bad_at {t : ℝ} (ht : 0 < t) (hn : ¬fromPole K o t) :
    ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
      ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ ∀ u ∈ Set.Ioo l r,
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t o (γ a)) d u :=
  s.interval_at k o ht (by rwa [s.from_pole k o])

theorem Symmetric.irreducible_at (o : X) (i : Irreducible X) (n : ¬Listed X) :
    {t | fromPole K o t}.Finite ∧ LateRiseAt K o :=
  ⟨(s.global_at k o).2 n,s.rise_at k o (s.excluded k i n).2⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V}

theorem Symmetric.torus_at (o : X) [DiscreteTopology L] [IsZLattice ℝ L] (e : X ≃ᵢ Flat L) :
    PoleClaim K o (FlatList L) ∧ (¬FlatList L → LateRiseAt K o) := by
  cases BorelSpace.measurable_eq (α := X)
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨ha,hb⟩ := ((torus_all L).2 s e).2 μ K k
  exact ⟨s.at_pole k o ha,fun n => s.rise_at k o (hb n).2⟩

end
end PolarHeat.Riemann
