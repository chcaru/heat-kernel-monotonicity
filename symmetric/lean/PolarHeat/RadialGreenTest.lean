/-
Test a classical function against a radial eigenfunction using the periodic weighted flux.
-/
import PolarHeat.PolarDomain
import PolarHeat.RadialOrthogonality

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

variable {u v : V → ℝ}

theorem test_classical (p : CentralForm R L) (hn : Natural R n)
    (hf : RadialEigen R L t f) (hu : Periodic L u) (hv : Continuous v)
    (hk : ClassicalPart R u v) :
    (∫ x, jac R n x * f x * v x ∂μ) = t * ∫ x, jac R n x * f x * u x ∂μ := by
  let d := stdOrthonormalBasis ℝ V
  have U := b.twice_component p hn hf.periodic hu hf.smooth hk.1
  have W := b.twice_component p hn hu hf.periodic hk.1 hf.smooth
  have h : (∫ x,jac R n x * (u x * radialOp R f x - f x * radialOp R u x) ∂μ) = 0 := by
    simp_rw [← trace_sum,mul_sum,mul_sub]
    rw [integral_finsetSum]
    · exact sum_eq_zero fun i _ => by rw [integral_sub (W _).1 (U _).1,(W _).2,(U _).2,sub_zero]
    exact fun i _ => (W (d i)).1.sub (U (d i)).1
  have hm := (jac_limited R n).1.mul hf.smooth.continuous
  have h₁ : Integrable (fun x => jac R n x * f x * v x) μ := b.integrable (hm.mul hv)
  have h₂ : Integrable (fun x => jac R n x * f x * u x) μ := b.integrable (hm.mul hk.1.continuous)
  rw [← integral_const_mul,← sub_eq_zero,
    ← integral_sub h₁ (h₂.const_mul t),
    ← h]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  by_cases hx : Free R x
  · rw [hk.2 x hx,hf.equation x hx];ring
  simp [jac_zero p hn hx]

end Average

end
end PolarHeat.Harmonic
