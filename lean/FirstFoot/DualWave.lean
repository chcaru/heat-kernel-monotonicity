/-
The parity character shifts the dual Gaussian by half the degree.
-/
import FirstFoot.ParaSeeds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

def freq (n : ℕ) (j : ℤ) : ℝ := j - (n:ℝ)/2

def xi (n : ℕ) (j : ℤ) : ℂ := 2*π*I*freq n j

def bell (n : ℕ) (t : ℝ) (j : ℤ) := exp (-(π^2/t)*(freq n j)^2)

def term (n r k : ℕ) (y t v : ℝ) (j : ℤ) : ℂ :=
  (-xi n j)^k * (xi n j)^r * bell n t j * Complex.exp (xi n j * (y-v:ℝ))

def dual (n r k : ℕ) (y t v : ℝ) := ∑' j, term n r k y t v j

def weight (t v : ℝ) := √(t/π) * exp (-t*v^2)

theorem weight_pos {t : ℝ} (ht : 0 < t) (v : ℝ) : 0 < weight t v := by
  unfold weight
  positivity

theorem complex_wave (n : ℕ) (j : ℤ) :
    (wave n j : ℂ) = Complex.exp (j*((n:ℂ)*(π*I))) := by
  rw [Complex.exp_int_mul,Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  simp only [wave,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,pow_mul]
  rcases Int.natAbs_eq j with h|h
  · exact (congrArg (fun k : ℤ => ((-1:ℂ)^n)^k) h).trans (zpow_natCast _ _) |>.symm
  have he := congrArg (fun k : ℤ => ((-1:ℂ)^n)^k) h
  rw [zpow_neg,zpow_natCast,← inv_pow,← inv_pow,inv_neg,inv_one] at he
  exact he.symm

def center (n : ℕ) (t u : ℝ) : ℂ := n*I/2 - (t:ℂ)*u/π

theorem original (n : ℕ) (t v y : ℝ) (j : ℤ) :
    (exp (-t*v^2) : ℂ) * (Gaussian.atom n 0 j y t (2*t*v) : ℂ) =
      (exp (-t*(y-v)^2) : ℂ) * Complex.exp
        (-π*((t/π:ℝ):ℂ)*j^2 + 2*π*center n t (y-v)*j) := by
  simp only [Gaussian.atom,pow_zero,mul_one,Complex.ofReal_mul,complex_wave,Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  unfold center
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp
  ring

end DualHeat

end
end HeatKernel.FirstFoot
