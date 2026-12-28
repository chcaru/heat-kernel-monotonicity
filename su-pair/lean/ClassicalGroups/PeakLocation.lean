/-
A bounded remainder in the reciprocal peak location.
-/
import ClassicalGroups.MainTurn

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


def shift := 3/2 - π^2/6
def offset (n : ℕ) (T : ℝ) := T - (n:ℝ)^2/2

namespace Peak

variable (p : Peak n T)
include p

theorem leading :
    offset n T = (n:ℝ) - 3/2 - rho n/T + T/n + correction n T := by
  have he := p.zero
  unfold score order dimHalf decay at he
  unfold offset
  rw [show (1-1/(n:ℝ))*T = T - T/n by ring] at he
  linarith

theorem spread : |offset n T| ≤ 40*n := by
  have hn := p.plateau.npos
  have he := abs_le.mp (correction_bound p.plateau)
  have ht := p.pos
  have h : T/n ≤ (n:ℝ) := (div_le_iff₀ (by positivity)).mpr (by nlinarith [p.high])
  rw [p.leading,abs_le]
  constructor <;> linarith [p.big.big,p.big.errors,div_nonneg (rho_nonneg hn) ht.le,
    rho_control p.plateau,show (0:ℝ) ≤ T/n by positivity]

theorem energy_offset : |rho n/T - (π^2/6)*n| ≤ 400 := by
  have ht := p.pos
  have hn := p.plateau.npos
  have hh : |1+2*offset n T| ≤ 81*n := by
    rw [abs_le];constructor <;> linarith [abs_le.mp p.spread,p.big.big]
  have he : rho n/T - (π^2/6)*n = -(π^2*n*(1+2*offset n T))/(12*T) := by
    rw [rho,offset];field_simp;ring
  rw [he,abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < π^2*n),
    abs_of_pos (by positivity : 0 < 12*T),div_le_iff₀ (by positivity)]
  have hπ : π^2 ≤ 16 := by nlinarith [pi_pos,pi_lt_four]
  calc
    _ ≤ 16*(n:ℝ)*(81*n) := by gcongr
    _ ≤ _ := by nlinarith [p.low]

theorem two_terms : |T - ((n:ℝ)^2/2 + shift*n)| ≤ errorCap + 450 := by
  have hn := p.plateau.npos
  have h : |offset n T/n| ≤ 40 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < n),div_le_iff₀ (by positivity)]
    exact p.spread
  have he : T - ((n:ℝ)^2/2 + shift*n) =
      -3/2 - (rho n/T - (π^2/6)*n) + offset n T/n + correction n T := by
    have hf : offset n T/n = T/n - (n:ℝ)/2 := by
      unfold offset;field_simp
    rw [hf,shift]
    unfold offset at *
    linarith [show T - (n:ℝ)^2/2 = _ from p.leading]
  rw [he,abs_le]
  constructor <;> linarith [abs_le.mp h,abs_le.mp p.energy_offset,
    abs_le.mp (correction_bound p.plateau)]

end Peak
end
end HeatKernel.FirstFoot.ShortTime
