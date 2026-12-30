/-
Realize the weighted L² space isometrically by multiplying by the square root of the Jacobian.
-/
import PolarHeat.PolarPairing

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
open scoped InnerProductSpace
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

lemma weighted_mem (R : ι → Factor V) (n : ι → ℕ) (h : Continuous F) :
    MemLp (fun x => (√(jac R n x):ℂ) * F x) 2 μ := by
  have hc : Continuous (fun x => (√(jac R n x):ℂ) * F x) :=
    (Complex.continuous_ofReal.comp (jac_limited R n).1.sqrt).mul h
  obtain ⟨C,hC⟩ := b.compact.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (b.carries.mono hC)

omit b in
/-- Standard realization of the Jacobian space in ordinary L² by multiplication by √J. -/
def lift (R : ι → Factor V) (n : ι → ℕ) (F : V → ℂ) (h : Continuous F) : Lp ℂ 2 μ :=
  (b.weighted_mem R n h).toLp _

theorem lifted (R : ι → Factor V) (n : ι → ℕ) (hf : Continuous F) :
    b.lift R n F hf =ᵐ[μ] fun x => (√(jac R n x):ℂ) * F x :=
  (b.weighted_mem R n hf).coeFn_toLp

theorem inner_lift (R : ι → Factor V) (n : ι → ℕ) (hf : Continuous F) (hg : Continuous G) :
    ⟪b.lift R n F hf,b.lift R n G hg⟫_ℂ = pair μ R n G (star F) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.lifted R n hf,b.lifted R n hg] with x hx hy
  rw [hx,hy,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  change _ = (jac R n x:ℂ) * G x * starRingEnd ℂ (F x)
  have he : (√(jac R n x):ℂ) ^ 2 = jac R n x := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (jac_nonneg ..)]
  linear_combination G x * starRingEnd ℂ (F x) * he

end Average

end
end PolarHeat.Harmonic
