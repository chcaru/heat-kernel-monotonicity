/-
Any nonzero scaled logarithmic derivative limit at a contact rules out infinitely many good times.
-/
import PolarHeat.ManifoldContactGradient

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Deck
variable {z v : V}
include q

open Real Geometry Module

theorem Restricted.contact_finite {x : V} (h : Contact Λ x) {b : ℝ → ℝ} {B : ℝ}
    (hb : B ≠ 0)
    (hl : Tendsto (fun t => b t * fderiv ℝ (log ∘
      (fun w : V => K t (q.expo 0) (q.expo (q.J.axis w)))) x v)
      (𝓝[>] (0:ℝ)) (𝓝 B)) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    {t | Good K t}.Finite ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (G t) x v ≠ 0 := by
  intro G
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (G t) x v ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,hl.eventually_ne hb] with t ht hne
    intro he
    apply hne
    have hf := q.flat_facts s k t ht
    change b t * fderiv ℝ (log ∘ G t) x v = 0
    have hp : 0 < G t x := hf.2.2 x
    have hs : ContDiff ℝ 2 (G t) := hf.1
    rw [Spatial.log_gradient hs.contDiffAt hp,he,zero_div,mul_zero]
  refine ⟨?_,hn⟩
  have hr := q.regular_profile s k
  change (timesOf K).Finite
  rw [hr.2]
  refine hr.1.test ?_ hn
  intro t ht
  rw [← hr.2] at ht
  rw [q.contact_gradient s k h ht]
  rfl
end
end PolarHeat.Riemann
