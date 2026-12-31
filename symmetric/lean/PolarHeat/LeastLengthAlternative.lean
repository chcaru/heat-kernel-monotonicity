/-
The exact four time quantifiers, finite exception set and a single complete geodesic with positive endpoint derivative for all sufficiently late times.
-/
import PolarHeat.LeastLengthTests

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {γ : ℝ → X} (s : Symmetric E X)

namespace Affine
open scoped unitInterval

open IsolatedSymmetry
variable {o : X} {u : ℝ → X → ℝ} {P : Prop}

include s

def Classification (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (o : X) (u : ℝ → X → ℝ) (P : Prop) :=
  List.TFAE [∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, Good E o u (t n),
    ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, γ 0 = o → Minimizing E γ → γ 1 ≠ o →
      StrictAntiOn (u t ∘ γ) I,
    P, ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, Good E o u (t n)] ∧
    (¬P → {t | Good E o u t}.Finite)

def Fixed (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (o : X) (u : ℝ → X → ℝ) :=
  ∃ γ : ℝ → X, γ 0 = o ∧ Minimizing E γ ∧ γ 1 ≠ o ∧
    ∃ T > (0:ℝ), ∀ t ≥ T, ∀ᶠ v in 𝓝 (1:ℝ),
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (u t ∘ γ) d v

theorem classification : Classification E o u P ↔ alternative o u P := by
  unfold Classification alternative
  rw [strict s]
  simp_rw [good s]

theorem fixed : Fixed E o u ↔ eventualRise o u := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  constructor
  · rintro ⟨γ,hg,h,hn,ht⟩
    obtain ⟨a,b⟩ := shortest.mp (least_length.mp h)
    rw [hg] at a
    exact ⟨γ,hg,a,b,dist_pos.mpr hn.symm,ht⟩
  rintro ⟨γ,hg,a,b,hn,ht⟩
  rw [← hg] at a
  exact ⟨γ,hg,least_length.mpr (shortest.mpr ⟨a,b⟩),(dist_pos.mp hn).symm,ht⟩

end Affine

end
end PolarHeat.Riemann
