/-
Control the pole derivative of the defect by the undifferentiated positive trial.
-/
import PolarHeat.PoleErrorForm
import PolarHeat.ErrorDomination
import PolarHeat.ControlledResidual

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
theorem pole_control (ha : a ∈ S) (v : E) (hn : 2 ≤ n) :
    Controlled (variation (force G F r χ n) a v) (trial G F r χ n a) 0 := by
  obtain ⟨R,hR,h⟩ := (b.pole_error ha v n).dominates (b.moving.normal a)
    b.cutoff b.core_support (b := 0) (by omega) n
  refine ⟨R,hR,?_⟩
  filter_upwards [h] with t ht y
  by_cases hy : y ∈ F a '' ball 0 r
  · obtain ⟨u,hu,rfl⟩ := hy
    have hh := ht u
    rw [if_pos hu] at hh
    rw [trial,(b.window a ha).value hu]
    exact hh
  have h₁ : y ∉ F a '' tsupport χ :=
    fun h => hy (Set.image_mono b.support h)
  rw [(b.first_support ha h₁ v n t).2,trial,Window.push,if_neg hy,abs_zero,mul_zero,mul_zero,
    zero_add]
  exact (exp_pos _).le
end Patch
end Moving
end
end PolarHeat.Riemann
