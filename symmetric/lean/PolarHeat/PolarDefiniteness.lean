/-
A continuous invariant eigenfunction with zero weighted norm vanishes even on the walls.
-/
import PolarHeat.EigenfunctionDetection
import PolarHeat.AverageSupport

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

theorem definite (p : CentralForm R L) (hf : ComplexEigen R L t F)
    (h : pair μ R n F (fun x => star (F x)) = 0) : F = 0 := by
  let g := fun x => jac R n x * ‖F x‖ ^ 2
  have hc : Continuous g := (jac_limited R n).1.mul (hf.cont.norm.pow 2)
  have hp : Periodic L g := by
    intro x z hz
    simp only [g,jac_periodic p n x z hz,hf.periods x z hz]
  have he : (∫ x, g x ∂μ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← h]
    change Complex.ofRealCLM _ = _
    rw [← Complex.ofRealCLM.integral_comp_comm (b.integrable hc)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change ((jac R n x * ‖F x‖ ^ 2 : ℝ):ℂ) = (jac R n x:ℂ) * F x * starRingEnd ℂ (F x)
    rw [mul_assoc,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul]
  have hx : {x | Free R x}.EqOn F 0 := by
    intro x hx
    change F x = 0
    by_contra hu
    have ht : 0 < g x := mul_pos (jac_pos _ hx) (sq_pos_of_pos (norm_pos_iff.mpr hu))
    exact (b.positive hc hp (fun _ => mul_nonneg (jac_nonneg ..) (sq_nonneg _)) ht).ne' he
  funext x
  exact hx.closure hf.cont continuous_const (free_dense p x)

end Average

end
end PolarHeat.Harmonic
