/-
Compute the total volume and specialize to the reciprocal degree when the fibres have equal size.
-/
import PolarHeat.CoverRawIntegral

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

open Sheets
open Volume

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α : Measure X} {β : Measure Y}

variable [CompactSpace X] [CompactSpace Y]

include c

theorem integrate_card (a : Raw E α) (d : Raw F β) :
    α.real univ = ∫ z, (Nat.card (p ⁻¹' {z}) : ℝ) ∂β := by
  simpa only [integral_const,smul_eq_mul,mul_one,Sheets.total_one] using
    c.raw_integral a d (g:=fun _ => 1) continuous_const

theorem ratio [Nonempty Y] (a : Raw E α) (d : Raw F β) {m : ℕ}
    (h : ∀ z, Nat.card (p ⁻¹' {z}) = m) :
    β.real univ / α.real univ = (m : ℝ)⁻¹ := by
  haveI := d.locally_finite
  have hp : 0 < β.real univ :=
    ENNReal.toReal_pos (d.positive _ isOpen_univ univ_nonempty).ne' (measure_ne_top β univ)
  rw [c.integrate_card a d]
  simp only [h,integral_const,smul_eq_mul,div_eq_mul_inv,mul_inv]
  rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem preconnected_ratio [PreconnectedSpace Y] (a : Raw E α) (d : Raw F β) (z : Y) :
    β.real univ / α.real univ = (Nat.card (p ⁻¹' {z}) : ℝ)⁻¹ :=
  letI : Nonempty Y := ⟨z⟩
  c.ratio a d fun w => (Sheets.degree c.2.1 c.1).apply_eq_of_preconnectedSpace w z

end RiemannianCover
end
end PolarHeat.Riemann
