/-
A uniform derivative estimate on the entire manifold for the moving parametrix.
-/
import PolarHeat.PolePhaseRate

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [IsManifold 𝓘(ℝ,E) ∞ X] {v : E}
open Pole
include b

open Real
theorem remainder_bound (ha : a ∈ S) (v : E) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y,
      |variation (trial G F r χ n) a v t y +
        phaseRate x Z d a v y * trial G F r χ n a t y / t| ≤
        C * trial G F r χ n a t y + exp (-R/(4*t)) := by
  obtain ⟨C,hC,R,hR,h⟩ := b.core_bound ha v n
  refine ⟨C,hC,R,hR,?_⟩
  filter_upwards [h] with t ht y
  by_cases hy : y ∈ F a '' tsupport χ
  · obtain ⟨u,hu,rfl⟩ := hy
    have hs : F a u ∈ closedBall x (d/2) := by
      have hl := b.close hu
      rw [mem_ball,dist_zero_right] at hl
      rw [mem_closedBall]
      linarith [(b.window a ha).distance u (b.support hu),b.small a ha,
        dist_triangle (F a u) (F a 0) x]
    rw [phaseRate,Set.indicator_of_mem hs]
    have hv := ht u hu
    rw [← (b.window a ha).value (b.support hu) (Geometry.cutoff (G a) χ n) t] at hv
    exact hv
  have hz := (b.common_support ha hy n t).self_of_nhds.1
  have hh := (b.first_support ha hy v n t).1
  rw [remainder,hz,mul_zero,zero_div,add_zero] at hh
  rw [hz,hh,mul_zero,zero_div,zero_add,abs_zero,mul_zero,zero_add]
  exact (exp_pos _).le
end Patch
end Moving
end
end PolarHeat.Riemann
