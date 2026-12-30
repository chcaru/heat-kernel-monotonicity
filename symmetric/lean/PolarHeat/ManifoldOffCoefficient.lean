/-
The normalized two-term expansion on compact off-cut sets, including chamber walls through zero.
-/
import PolarHeat.CompactOffError
import PolarHeat.ManifoldOffCut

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

theorem Restricted.off_coefficient :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    ∃ c : ℝ, 0 < c ∧
    Tendsto (fun t => t^((finrank ℝ E : ℝ)/2) * K t (q.expo 0) (q.expo 0))
      (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    ∀ S : Set V, IsCompact S → (∀ y ∈ S, InCell Λ y ∧ Single Λ y) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ S,
      G t y = c * t ^ (-(finrank ℝ E : ℝ)/2) * exp (-‖y‖^2 / (4*t)) * amp Q y *
        (1 + t * correction Q G y + offError Q G t y) ∧
      ContDiffAt ℝ ∞ (correction Q G) y ∧ ContDiffAt ℝ 2 (offError Q G t) y ∧
      Spatial.size (offError Q G t) y ≤ C * t^2 := by
  intro G
  have h₀ : InCell Λ 0 := ⟨Λ.zero_mem,fun y _ => by rw [sub_zero,norm_zero]; exact norm_nonneg _⟩
  have h₁ : Single Λ 0 := by
    refine ⟨0,h₀,fun y hy => ?_⟩
    simpa using hy.2 0 Λ.zero_mem
  obtain ⟨b⟩ := q.interior s k 0 h₀ h₁
  refine ⟨(heatMass Q G)⁻¹,?_,?_,fun S hS h => ?_⟩
  · rw [b.mass_eq]
    exact inv_pos.mpr b.package.positive
  · simpa only [q.half_dimension,map_zero,one_div,b.mass_eq,G] using b.package.diagonal
  have ha (y) (hy : y ∈ S) := q.interior s k y (h y hy).1 (h y hy).2
  obtain ⟨C,hC,hb⟩ := off_bound hS ha
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t ht hp y hy
  obtain ⟨a⟩ := ha y hy
  have he := a.off_formula.self_of_nhds t hp
  rw [q.pulse_eq,← mul_assoc] at he
  exact ⟨he,a.smooth_correction,ht y hy⟩
end
end PolarHeat.Riemann
