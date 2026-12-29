/-
Closure of the expansion under every space-time derivative.
-/
import PolarHeat.PolarWave

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

namespace Spectrum

variable [FiniteDimensional ℝ V] (D : Spectrum V ι)

def step (b : ℝ × V) : Spectrum V ι where
  rate := D.rate
  freq := D.freq
  coeff i := D.coeff i * D.phase i b
  energy := D.energy
  finite := D.finite
  trace t ht := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le) ?_
      ((D.majorant_sum ht).mul_right ‖b‖)
    intro i
    have he := (D.phase i).le_of_opNorm_le (D.phase_norm i) b
    rw [norm_mul, majorant]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (norm_nonneg (D.coeff i))) (exp_pos _).le)
    exact le_of_eq (by ring)

theorem derivative (hz : 0 < z.1) :
    HasFDerivAt D.traceAt (∑' i, D.term i z • D.phase i) z := by
  let U : Set (ℝ × V) := {y | z.1/2 < y.1}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hc : Convex ℝ U := convex_halfSpace_gt (ContinuousLinearMap.fst ℝ ℝ V).isLinear _
  have hu : z ∈ U := half_lt_self hz
  exact hasFDerivAt_tsum_of_isPreconnected (f := D.term)
    (f' := fun i y => D.term i y • D.phase i) (D.majorant_sum (half_pos hz)) ho
    hc.isPreconnected (fun i y _ => D.diff_term i y)
      (fun i _ he => D.diff_bound i (le_of_lt he)) hu (D.term_sum hz) hu

theorem step_eq (hz : 0 < z.1) (b : ℝ × V) :
    fderiv ℝ D.traceAt z b = (D.step b).traceAt z := by
  rw [(D.derivative hz).fderiv]
  have hs : Summable (fun i => D.term i z • D.phase i) :=
    Summable.of_norm_bounded (f := fun i => D.term i z • D.phase i) (D.majorant_sum hz)
      (fun i => D.diff_bound (z := z) i le_rfl)
  refine ((ContinuousLinearMap.apply ℝ ℂ b).map_tsum hs).trans ?_
  apply tsum_congr
  intro i
  change D.term i z * D.phase i b = (D.coeff i * D.phase i b) * Complex.exp (D.phase i z)
  rw [term,mul_right_comm]

end Spectrum
end
end PolarHeat
