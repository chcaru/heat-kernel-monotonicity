/-
Nonnegative densities, including normalized volume, define positive functionals.
-/
import PolarHeat.PositiveTest

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

variable [CompactSpace X] {l : StrongDual ℝ C(X,ℝ)} {f g : C(X,ℝ)}

theorem positive_of_mono (h : ∀ f g : C(X,ℝ), (∀ x, f x ≤ g x) → l f ≤ l g) :
    Positive l := by
  have hh : 0 ≤ l 1 := by simpa using h 0 1 (by simp)
  refine l.opNorm_le_bound hh fun u => ?_
  have h₁ : ∀ x, u x ≤ (‖u‖ • (1:C(X,ℝ))) x := by
    intro x
    simpa using (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (u.norm_coe_le_norm x))
  have h₂ : ∀ x, (-‖u‖ • (1:C(X,ℝ))) x ≤ u x := by
    intro x
    have he := u.norm_coe_le_norm x
    rw [Real.norm_eq_abs,abs_le] at he
    simpa using he.1
  simpa [abs_le,Real.norm_eq_abs,mul_comm] using And.intro (h _ _ h₂) (h _ _ h₁)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem positive_law (hf : ∀ x, 0 ≤ f x) : Positive (functional μ f) := by
  refine positive_of_mono fun u v h => ?_
  rw [apply_integral,apply_integral]
  exact integral_mono (Walk.int (f.continuous.mul u.continuous) μ)
    (Walk.int (f.continuous.mul v.continuous) μ)
    (fun x => mul_le_mul_of_nonneg_left (h x) (hf x))

end
end PolarHeat.Riemann.Diffusion
