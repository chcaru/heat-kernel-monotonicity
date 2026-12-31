/-
The flat restriction of heat evolution from any continuous pole-invariant datum solves the regular polar equation with Neumann conditions on every affine root wall.
-/
import PolarHeat.PreservedPoleData
import PolarHeat.ClippedEnergyOrder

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

open Harmonic
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

theorem Restricted.evolution (hσ : ∀ y, AtPoint E y (σ y)) (hf : Continuous f)
    (hi : PoleInvariant σ (q.expo 0) f) :
    let G := fun t => action μ K f t ∘ (q.expo ∘ q.J.axis)
    ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1} ∧
    (∀ t, 0 < t → SmoothFlat Q Λ (G t)) ∧
    (∀ t, 0 < t → ∀ i x, (Q i).Singular x → fderiv ℝ (G t) x (Q i).a = 0) ∧
    (∀ t, 0 < t → ∀ x, PDE.Free Q x →
      HasDerivAt (fun s => G s x) (radialOp Q (G t) x) t) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  intro G
  have b := q.restriction s σ hσ
  obtain ⟨_,_,_,hg,_⟩ := q.presentation s
  have hh := k.solves f hf
  have hu (t) (ht : 0 < t) := s.invariant_data k hf hi ht.le
  have hs : ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1} :=
    k.smooth_along hf (q.smooth.comp q.J.axis.toContinuousLinearMap.contMDiff)
  have hc (t) (ht : 0 < t) : SmoothFlat Q Λ (G t) := by
    have hx := b.restrict _ (hh.slice ht.le) (hu t ht)
    exact ⟨hs.comp_contDiff (f := fun v => (t,v)) (contDiff_const.prodMk contDiff_id)
      (fun _ => ht),hx.periodic,hx.weyl⟩
  refine ⟨hs,hc,fun t ht i _ hx => (hc t ht).wall hg.central i hx,?_⟩
  intro t ht x hx
  rw [← (b.operator _ (hh.twice t ht) (hu t ht)).2 x hx]
  exact hh.equation _ ht _

end
end PolarHeat.Riemann
