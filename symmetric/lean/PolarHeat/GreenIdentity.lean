/-
Weighted integration by parts on the full flat torus, valid at simple as well as multiple walls.
-/
import PolarHeat.FluxTrace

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


variable {n : ι → ℕ}

include b

lemma component (q : CentralForm R L) (hn : Natural R n) (a : Periodic L f) (c : Periodic L g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : V) :
    Integrable (fun x => jac R n x * term R f g v x) μ ∧
    (∫ x,jac R n x * term R f g v x ∂μ) = 0 := by
  refine b.slope ((jac_limited R n).mul (limited_smooth (flux_smooth hf hg v))) ?_
    (fun x => flux_deriv hn hf hg x v)
  intro x z hz
  simp only [jac_periodic q n x z hz,flux_periodic a c hg v x z hz]

variable [FiniteDimensional ℝ V]

theorem green (q : CentralForm R L) (hn : Natural R n) (a : Periodic L f) (c : Periodic L g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x,jac R n x * (f x * radialOp R g x - g x * radialOp R f x) ∂μ) = 0 := by
  let d := stdOrthonormalBasis ℝ V
  have U := b.component q hn a c hf hg
  have W := b.component q hn c a hg hf
  simp_rw [← trace_sum,mul_sum,mul_sub]
  rw [integral_finsetSum]
  · refine sum_eq_zero fun i _ => ?_
    rw [integral_sub (U _).1 (W _).1,(U _).2,(W _).2,sub_zero]
  exact fun i _ => (U (d i)).1.sub (W (d i)).1


end Average
end
end PolarHeat.Harmonic
