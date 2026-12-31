/-
The exact four-way equivalence and finite alternative at a single prescribed pole.
-/
import PolarHeat.FixedRiseAtPole
import PolarHeat.IntrinsicClassification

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

def fromPole (K : ℝ → X → X → ℝ) (o : X) (t : ℝ) :=
  0 < t ∧ ∀ γ : ℝ → X, γ 0 = o → Segment γ →
    AntitoneOn (fun u => K t o (γ u)) (Set.Icc (0:ℝ) 1)

def PoleClaim (K : ℝ → X → X → ℝ) (o : X) (P : Prop) :=
  List.TFAE [∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, fromPole K o (t n),
    ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, γ 0 = o → Segment γ → 0 < dist o (γ 1) →
      StrictAntiOn (fun u => K t o (γ u)) (Set.Icc (0:ℝ) 1),
    P, ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, fromPole K o (t n)] ∧
    (¬P → {t | fromPole K o t}.Finite)

theorem Symmetric.from_pole (o : X) : Good K = fromPole K o :=
  funext (fun t => propext (s.good_at k o t))

theorem Symmetric.at_pole (o : X) (h : Equivalent K P) : PoleClaim K o P := by
  unfold PoleClaim
  rw [← s.from_pole k,← s.strict_at k]
  exact ⟨h,h.finite⟩

theorem Symmetric.global_at (o : X) : PoleClaim K o (Listed X) :=
  s.at_pole k o (s.classification k)

end
end PolarHeat.Riemann
