/-
A common quadratic upper bound at all minimizing midpoints on a compact Riemannian manifold.
-/
import PolarHeat.LongHinge
import PolarHeat.LocalMidpointBound
import PolarHeat.IntrinsicJoining
import PolarHeat.SharpEstimate

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric Bridge
variable {a b y : X}

include E in
theorem quadratic_gap [CompactSpace X] : ∃ C > (0:ℝ),
    ∀ a z b : X, b ∈ midpoints a z → ∀ y, gap a z y ≤ C * dist y b ^ 2 := by
  let Q := fun c : ℝ => fun _ : Unit => fun b : X =>
    ∀ a z : X, b ∈ midpoints a z → ∀ y, c * gap a z y ≤ dist y b ^ 2
  have hQ : ∃ c > 0, ∀ᶠ t in (pure () : Filter Unit), ∀ b, Q c t b := by
    apply compact_bound
    · intro a _ r ha _ b h u v hm y
      exact (mul_le_mul_of_nonneg_right ha (gap_nonneg _ _ _)).trans (h u v hm y)
    intro b
    obtain ⟨C,hC,U,hU,h⟩ := local_gap (E := E) b
    obtain ⟨W,hW,c,hc,hh⟩ := rescale_gap (segments E) hU hC h
    exact ⟨W,hW,c,hc,Eventually.of_forall fun _ => hh⟩
  obtain ⟨c,hc,h⟩ := hQ
  refine ⟨1/c,by positivity,fun a z b hm y => ?_⟩
  rw [one_div,← div_eq_inv_mul,le_div_iff₀' hc]
  exact (eventually_pure.mp h) b a z hm y
end
end PolarHeat.Riemann
