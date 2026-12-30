/-
Rigidity and strict eventual sign of finite sums of mixed endpoint derivatives for smooth symmetric heat kernels.
-/
import PolarHeat.EndpointJets

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t u : ℝ} {x y : X}

namespace HeatKernel
variable (k : HeatKernel E μ K)

open Representation
variable [IsProbabilityMeasure μ] {s : ℝ}
    (bal : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    (reg : ∀ t, 0 < t → ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞
      (Function.uncurry (K t)))
    {ι : Type} [Fintype ι] (c : ι → ℝ) (p q : ι → TestJet E X)
include bal reg

theorem jet_series : ShiftedSeries (Diffusion.bands k.operator)
    (fun t => ∑ i, c i * (p i).mixed (q i) (K t)) := by
  intro e he
  let a := k.signal (e/2)
  have ha := k.signal_smooth (half_pos he) (reg _ (half_pos he))
  obtain ⟨D,hD⟩ := (k.diffusion bal).combinations
    (fun i => c i • (p i).read a) (fun i => (q i).read a)
  refine ⟨D,fun t ht => ?_⟩
  dsimp only
  rw [hD t ht,show K (e+t) = _ from funext fun x => funext fun y => k.sandwich bal ht he x y]
  apply Finset.sum_congr rfl
  intro i _
  rw [(p i).pair _ ha,real_inner_smul_left]

omit [IsProbabilityMeasure μ] in
include k in
theorem jet_rigidity :
    let f := fun t => ∑ i, c i * (p i).mixed (q i) (K t)
    AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
    (((∃ᶠ t in atTop, f t = 0) ∨ ∃ b : ℝ, 0 < b ∧ ∃ᶠ t in 𝓝[≠] b, f t = 0) →
      ∀ t, 0 < t → f t = 0) ∧
    ((¬ ∀ t, 0 < t → f t = 0) → (∀ᶠ t in atTop, f t < 0) ∨ ∀ᶠ t in atTop, 0 < f t) := by
  haveI := k.volume.1
  have h := k.jet_series bal reg c p q
  exact ⟨h.analytic,h.rigidity,h.eventual_sign⟩

end HeatKernel
end
end PolarHeat.Riemann
