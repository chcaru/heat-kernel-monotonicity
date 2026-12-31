/-
Theorems 1.1 and 12.1 with just the heat flow from one unit mass.
-/
import PolarHeat.IsometricClassification
import PolarHeat.SingleSourceClaim

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [ConnectedSpace X] (r : Reflects X)
include r

/-- Geodesic decrease from one prescribed source. -/
def snapshot (o : X) (u : ℝ → X → ℝ) (t : ℝ) :=
  0 < t ∧ ∀ γ : ℝ → X, γ 0 = o → Segment γ →
    AntitoneOn (u t ∘ γ) (Set.Icc (0:ℝ) 1)

def alternative (o : X) (u : ℝ → X → ℝ) (P : Prop) :=
  List.TFAE [∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, snapshot o u (t n),
    ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, γ 0 = o → Segment γ → 0 < dist o (γ 1) →
      StrictAntiOn (u t ∘ γ) (Set.Icc (0:ℝ) 1),
    P, ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, snapshot o u (t n)] ∧
    (¬P → {t | snapshot o u t}.Finite)

def eventualRise (o : X) (u : ℝ → X → ℝ) :=
  ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
    ∃ T > (0:ℝ), ∀ t ≥ T, ∀ᶠ v in 𝓝 (1:ℝ),
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (u t ∘ γ) d v

theorem source_classification (o : X) :
    ForSource E o (fun u => alternative o u (SmoothListed E X) ∧
      (CoverCriterion.CompactIrreducible E X → ¬SmoothListed E X → eventualRise o u)) := by
  have s : Symmetric E X := criterion.mpr r
  rw [s.single]
  obtain ⟨a,h⟩ := classification (E:=E) r
  exact ⟨a,fun μ K k => (h μ K k).2.2 o⟩

end IsolatedSymmetry

end
end PolarHeat.Riemann
