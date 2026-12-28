/-
The double insertion in the second derivative. The transpose
contributions cancel, leaving only products of traces.
-/
import ClassicalGroups.Contractions

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open InnerProductSpace

def drift (c : ℝ) (p : ℕ → ℝ) (k : ℕ) :=
  (c * (4 * p (k+1) - 2 * p k) +
    ∑ j ∈ range k, (2 * p j * (2 * p (k-1-j)) -
      (4 * p (j+1) - 2 * p j) * (4 * p (k-1-j+1) - 2 * p (k-1-j))) / 4) / 4

namespace Axes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Anti E} {X : ι → Op E}
variable (h : Axes T X) (P : group T)

include h

theorem mixed (A C : Op E) :
    ∑ i, tr (A * (X i * C * X i)) =
      T.sign * tr (A * T.dual C) - tr A * tr C := by
  rw [← map_sum,← mul_sum,h.sandwich,mul_sub,map_sub,mul_smul_comm,mul_smul_comm,
    map_smul,map_smul,mul_one,smul_eq_mul,smul_eq_mul,mul_comm (tr C)]

theorem second_pair (j l : ℕ) :
    ∑ i, tr (B P ^ j * dB P (X i) * B P ^ l * rep P * X i) =
      (tr (B P ^ j) * tr (B P ^ l) - tr (wave P j) * tr (wave P l)) / 4 := by
  have he (Y : Op E) :
      tr (B P ^ j * dB P Y * B P ^ l * rep P * Y) =
        (tr (wave P j * (Y * wave P l * Y)) - tr (B P ^ j * (Y * B P ^ l * Y))) / 4 := by
    have hm : star (rep P) * (B P ^ l * (rep P * Y)) = B P ^ l * Y := by
      rw [← mul_assoc,B_comm',mul_assoc,← mul_assoc (star (rep P)),rep_left,one_mul]
    simp only [dB,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,map_smul,map_sub,
      smul_eq_mul,wave,mul_assoc,hm]
    ring
  simp_rw [he]
  rw [← Finset.sum_div,sum_sub_distrib,h.mixed,h.mixed,wave_dual,B_pow_dual,← pow_add]
  ring

theorem second_casimir (k : ℕ) :
    ∑ i, tr (secondTerm P (X i) k) =
      (T.sign - (Module.finrank ℂ E:ℂ)) * tr (wave P k) +
      ∑ j ∈ range k, (tr (B P ^ j) * tr (B P ^ (k-1-j)) -
        tr (wave P j) * tr (wave P (k-1-j))) / 4 := by
  simp only [secondTerm,dPower,add_mul,Finset.sum_mul,map_add,map_sum,sum_add_distrib]
  rw [add_comm,h.first_casimir,sum_comm]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => h.second_pair P j _)

theorem moment_lap (k : ℕ) :
    h.laplacian (fun Q => moment Q (k+1)) P =
      (k+1:ℝ) * drift (T.sign.re - (Module.finrank ℂ E:ℝ)) (moment P) k := by
  simp only [laplacian,second_moment,← mul_sum,← Complex.re_sum,h.second_casimir,
    tr_B,wave_trace,drift]
  norm_num [Complex.mul_re,Complex.div_re]
  ring
end Axes

end Polar
end
end HeatKernel.ClassicalGroups
