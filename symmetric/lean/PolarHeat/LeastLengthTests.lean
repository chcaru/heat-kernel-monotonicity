/-
Testing only smooth geodesics of least length yields exactly the same good times and the same strict inequality.
-/
import PolarHeat.LeastLengthEquation
import PolarHeat.SingleSourceProduct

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

def Good (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (o : X) (u : ℝ → X → ℝ) (t : ℝ) :=
  0 < t ∧ ∀ γ : ℝ → X, γ 0 = o → Minimizing E γ → AntitoneOn (u t ∘ γ) I

theorem good (t : ℝ) : Good E o u t ↔ snapshot o u t := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht,fun γ ho hg => ?_⟩
    obtain ⟨c,hc,he⟩ := extend s hg
    have hm := h c ((he (by simp)).trans ho) (least_length.mpr hc)
    intro a ha b hb hab
    simpa only [Function.comp_apply,he ha,he hb] using hm ha hb hab
  exact fun ⟨ht,h⟩ => ⟨ht,fun γ ho hg => h γ ho (shortest.mp (least_length.mp hg)).2⟩

theorem strict :
    (∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, γ 0 = o → Minimizing E γ → γ 1 ≠ o →
      StrictAntiOn (u t ∘ γ) I) ↔
    ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, γ 0 = o → Segment γ → 0 < dist o (γ 1) →
      StrictAntiOn (u t ∘ γ) I := by
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  constructor
  · intro h t ht γ ho hg hn
    obtain ⟨c,hc,he⟩ := extend s hg
    have hm := h t ht c ((he (by simp)).trans ho) (least_length.mpr hc)
      (by rw [he (by simp)]; exact (dist_pos.mp hn).symm)
    intro a ha b hb hab
    simpa only [Function.comp_apply,he ha,he hb] using hm ha hb hab
  exact fun h t ht γ ho hg hn => h t ht γ ho (shortest.mp (least_length.mp hg)).2
    (dist_pos.mpr hn.symm)

end Affine

end
end PolarHeat.Riemann
