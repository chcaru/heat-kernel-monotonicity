/-
Recover the product powers, the square root of the sine Jacobian, and their quotient.
-/
import PolarHeat.ChamberJacobians

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff

namespace Jacobian

variable {p g : ℝ → ℝ} {C : ℝ}

lemma Derives.product (d : Derives g p) (h : Generic R x) :
    half R g x = ∏ i, |g ⟪(R i).a,x⟫| ^ ((R i).m / 2) := by
  rw [half,Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (abs_pos.mpr (d.ne (h i))),Real.log_abs,mul_comm]

lemma density {n : ι → ℕ} (hn : Harmonic.Natural R n) (h : Generic R x) :
    half R sineFactor x = √(Harmonic.jac R n x) := by
  have e : (half R sineFactor x)^2 = Harmonic.jac R n x := by
    rw [circular.product h,← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul_natCast (abs_nonneg _),← hn]
    simp [sineFactor,Factor.phase]
  rw [← e,Real.sqrt_sq (show 0 ≤ half R sineFactor x from (exp_pos _).le)]

lemma amplitude (h : Generic R x) : amp R x = half R linearFactor x / half R sineFactor x := by
  rw [amp,half,half,← exp_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [logFactor,sinc_of_ne_zero (mul_ne_zero pi_ne_zero (h i).ne),
    log_div (h i).sin (mul_ne_zero pi_ne_zero (h i).ne),neg_sub,mul_sub]
  rfl
end Jacobian
end
end PolarHeat.ClassicalType
