/-
A test polynomial pairs only with its own full rate, including in a tie.
-/
import PolarHeat.GreenIdentity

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


variable [FiniteDimensional ℝ V] {n : ι → ℕ} {e a : ℝ}
include b

theorem orthogonal (q : CentralForm R L) (hn : Natural R n)
    (hf : Test L R e f) (hg : Test L R a g) (he : e ≠ a) :
    (∫ x,(jac R n x * f x) * g x ∂μ) = 0 := by
  have h₀ : rate e ≠ rate a := fun h => he (mul_left_cancel₀ (by positivity : (2*π)^2 ≠ 0) h)
  have h := b.green q hn hf.1 hg.1 hf.2.1 hg.2.1
  apply mul_left_cancel₀ (sub_ne_zero.mpr h₀)
  rw [mul_zero,← integral_const_mul,← h]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  by_cases hx : Free R x
  · rw [hg.2.2 x hx,hf.2.2 x hx];ring
  simp [jac_zero q hn hx]

theorem mean_zero (q : CentralForm R L) (hn : Natural R n) (hf : Test L R e f)
    (h : e ≠ 0) : (∫ x,jac R n x * f x ∂μ) = 0 := by
  have ht : Test L R 0 (fun _ => 1) := by
    refine ⟨fun _ _ _ => rfl,contDiff_const,fun x _ => ?_⟩
    simp [radialOp,rate,second]
  simpa using b.orthogonal q hn hf ht h

end Average
end
end PolarHeat.Harmonic
