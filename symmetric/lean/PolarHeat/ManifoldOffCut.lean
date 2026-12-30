/-
The full relative C² bound in a neighborhood of every off-cut point. One diagonal normalization works on the whole open cell.
-/
import PolarHeat.PhysicalPulse
import PolarHeat.RelativeC2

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

theorem Restricted.relative_off_cut :
    ∃ c : ℝ, 0 < c ∧
    Tendsto (fun t => t^((finrank ℝ E : ℝ)/2) * K t (q.expo 0) (q.expo 0))
      (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    ∀ x : V, InCell Λ x → Single Λ x →
      ∃ C : ℝ, 0 < C ∧ ∃ U ∈ 𝓝 x, IsOpen U ∧ ∃ H : ℝ → V → ℝ,
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ U,
          K t (q.expo 0) (q.expo (q.J.axis y)) =
            c * t ^ (-(finrank ℝ E : ℝ)/2) * exp (-‖y‖^2 / (4*t)) * amp Q y * (1 + H t y) ∧
          ContDiffAt ℝ 2 (H t) y ∧ Spatial.size (H t) y ≤ C * t := by
  let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
  have h₀ : InCell Λ 0 := ⟨Λ.zero_mem,fun y _ => by rw [sub_zero,norm_zero]; exact norm_nonneg _⟩
  have h₁ : Single Λ 0 := by
    refine ⟨0,h₀,fun y hy => ?_⟩
    simpa using hy.2 0 Λ.zero_mem
  obtain ⟨b⟩ := q.interior s k 0 h₀ h₁
  refine ⟨(heatMass Q G)⁻¹,?_,?_,fun x hx hs => ?_⟩
  · rw [b.mass_eq]
    exact inv_pos.mpr b.package.positive
  · simpa only [q.half_dimension,map_zero,one_div,b.mass_eq,G] using b.package.diagonal
  obtain ⟨a⟩ := q.interior s k x hx hs
  obtain ⟨C,hC,U,hU,ho,H,hH⟩ := a.uniform
  refine ⟨C,hC,U,hU,ho,H,?_⟩
  filter_upwards [hH] with t ht y hy
  have he := ht y hy
  rw [q.pulse_eq,← mul_assoc] at he
  exact he
end
end PolarHeat.Riemann
