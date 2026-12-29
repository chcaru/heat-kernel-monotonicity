/-
Absolute convergence permits integration of each grouped heat term. No assumption of a simple spectrum is required.
-/
import PolarHeat.LevelBounds

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

open MeasureTheory Module

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V} {f g : V → ℝ}
namespace Average

variable (b : Average L μ K) [IsProbabilityMeasure μ]


variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}
include b

theorem series (p : D.Positive) (hf : Continuous f) (ht : 0 < t) :
    HasSum (fun r => (∫ x,f x * D.layer r x ∂μ) * exp (-r*t))
      (∫ x,f x * D.profile t x ∂μ) := by
  haveI := D.countable
  let W := fun (r : Set.range D.rate) (x : V) => f x * (D.layer r x * exp (-r.val*t))
  let B := fun (r : Set.range D.rate) (x : V) => ‖f x‖ * (D.layer r 0 * exp (-r.val*t))
  have hs (x : V) := (D.on_range 0 ht).mul_left ‖f x‖
  have hi : Integrable (fun x => ∑' r, B r x) μ := by
    rw [show (fun x => ∑' r, B r x) = (fun x => ‖f x‖*D.profile t 0) from funext fun x => (hs x).tsum_eq]
    exact b.integrable (hf.norm.mul continuous_const)
  have hc (r) : Continuous (W r) := hf.mul ((D.layer_smooth _).continuous.mul continuous_const)
  have hb (r : Set.range D.rate) (x) : ‖W r x‖ ≤ B r x := by
    simp only [W,B,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (p.major r x)
      (exp_pos _).le) (norm_nonneg _)
  have h := hasSum_integral_of_dominated_convergence (F := W) (μ := μ)
    (f := fun x => f x * D.profile t x) B (fun r => (hc r).aestronglyMeasurable)
    (fun r => Eventually.of_forall (hb r)) (Eventually.of_forall fun x => (hs x).summable)
    hi (Eventually.of_forall fun x => (D.on_range x ht).mul_left (f x))
  refine (hasSum_subtype_iff_of_support_subset (s := Set.range D.rate) ?_).mp ?_
  · intro r hr
    by_contra hn
    have hz (x : V) : D.layer r x = 0 := (D.extract x).1 r hn
    exact hr (by simp [hz])
  convert! h using 1
  ext1 r
  simp only [Function.comp_apply,W,← mul_assoc,integral_mul_const]

end Average
end
end PolarHeat.Harmonic
