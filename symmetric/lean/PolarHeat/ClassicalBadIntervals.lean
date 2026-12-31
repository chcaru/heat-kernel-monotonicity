/-
An open interval of positive derivative on a complete affinely parametrized geodesic minimizing length on [0,1].
-/
import PolarHeat.LeastLengthGlobal

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (s : Symmetric E X)

namespace Affine
open IsolatedSymmetry

def BadArc (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (o : X) (u : ℝ → X → ℝ) (t : ℝ) :=
  ∃ γ : ℝ → X, γ 0 = o ∧ Minimizing E γ ∧ γ 1 ≠ o ∧
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ v ∈ Set.Ioo a b,
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (u t ∘ γ) d v

include s in
theorem intervals (o : X) :
    ForSource E o (fun u => ∀ t, 0 < t → ¬Good E o u t → BadArc E o u t) := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  letI := s.connected
  letI := borel X
  obtain ⟨a,h⟩ := source_product (IsolatedSymmetry.criterion.mp s) o (E:=E)
  refine ⟨a,?_⟩
  intro μ u v k t ht hn
  obtain ⟨γ,he,hg,hm,hd,hr⟩ := (h μ u v k).2.2 t ht (mt (good s t).mpr hn)
  refine ⟨γ,he,least_length.mpr (shortest.mpr ⟨?_,hm⟩),(dist_pos.mp hd).symm,hr⟩
  rw [he]
  exact hg

end Affine

end
end PolarHeat.Riemann
