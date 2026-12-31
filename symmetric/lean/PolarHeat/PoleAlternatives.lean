/-
Classification at a prescribed pole, including any irreducible Cartan presentation.
-/
import PolarHeat.PoleFailures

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

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} {ι : Type} [Fintype ι] {Q : ι → PDE.Factor V}

theorem Restricted.pole (q : Restricted E X Q L) (o : X) (c : Cartan Q) :
    PoleClaim K o (c.Listed L) ∧ (¬c.Listed L → LateRiseAt K o) := by
  obtain ⟨ha,hb⟩ := q.cartan s k c
  exact ⟨s.at_pole k o ha,fun n => s.rise_at k o (hb n).2⟩

theorem Symmetric.finite_at (o : X) (h : ¬Listed X) :
    ∃ B : Set ℝ, B.Finite ∧ B = {t | fromPole K o t} ∧
      ∀ t : ℝ, 0 < t → t ∉ B → ∃ γ : ℝ → X, γ 0 = o ∧
        Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
        ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ ∀ u ∈ Set.Ioo l r,
          ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t o (γ a)) d u :=
  ⟨_,(s.global_at k o).2 h,rfl,fun _ ht hn => s.bad_at k ht hn⟩

end
end PolarHeat.Riemann
