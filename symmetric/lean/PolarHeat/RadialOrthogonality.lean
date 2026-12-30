/-
Green's identity for any pair of periodic C² polar eigenfunctions at distinct eigenvalues.
-/
import PolarHeat.TwiceDifferentiableFlux
import PolarHeat.OrbitEigenfunctions

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

open MeasureTheory Module
variable {n : ι → ℕ} {f g : V → ℝ}

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ]

namespace Average
variable (b : Average L μ K)
include b

lemma twice_component (p : CentralForm R L) (hn : Natural R n) (a : Periodic L f)
    (c : Periodic L g) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (v : V) :
    Integrable (fun x => jac R n x * term R f g v x) μ ∧
    (∫ x,jac R n x * term R f g v x ∂μ) = 0 := by
  refine b.slope ((jac_limited R n).mul (limited_one (flux_one hf hg v))) ?_
    (fun x => centered_flux hn hf hg x v)
  intro x z hz
  simp only [jac_periodic p n x z hz,flux_periods a c hg v x z hz]

variable [FiniteDimensional ℝ V] {s : ℝ}

theorem eigen_integral (p : CentralForm R L) (hn : Natural R n)
    (hf : RadialEigen R L t f) (hg : RadialEigen R L s g) (he : t ≠ s) :
    (∫ x,(jac R n x * f x) * g x ∂μ) = 0 := by
  let d := stdOrthonormalBasis ℝ V
  have U := b.twice_component p hn hf.periodic hg.periodic hf.smooth hg.smooth
  have W := b.twice_component p hn hg.periodic hf.periodic hg.smooth hf.smooth
  have h : (∫ x,jac R n x * (f x * radialOp R g x - g x * radialOp R f x) ∂μ) = 0 := by
    simp_rw [← trace_sum,mul_sum,mul_sub]
    rw [integral_finsetSum]
    · exact sum_eq_zero fun i _ => by rw [integral_sub (U _).1 (W _).1,(U _).2,(W _).2,sub_zero]
    exact fun i _ => (U (d i)).1.sub (W (d i)).1
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  rw [mul_zero,← integral_const_mul,← h]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  by_cases hx : Free R x
  · rw [hg.equation x hx,hf.equation x hx];ring
  simp [jac_zero p hn hx]

end Average

end
end PolarHeat.Harmonic
