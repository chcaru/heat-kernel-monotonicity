/-
The pole factor and the central density with all scalar powers retained.
-/
import ClassicalGroups.PlateauScore

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


open Weyl

def common (n : ℕ) (T : ℝ) := factorials n / Lattice.constant n / Turns.scale n T
def dimHalf (n : ℕ) := ((n:ℝ)^2-1)/2
def rho (n : ℕ) := π^2*n*((n:ℝ)^2-1)/12
def decay (n : ℕ) := 1-1/(n:ℝ)
def scale0 (n : ℕ) := log (factorials n / Lattice.constant n) -
  (log (factorials n / √(n:ℝ)) +
    ↑(n-1:ℕ)*(log π/2) + (Weyl.degree n:ℝ)*log (2*π))

theorem common_pos (hn : 0 < n) (ht : 0 < T) : 0 < common n T :=
  div_pos (div_pos (factorials_pos n) (Lattice.constant_pos n)) (Turns.scale_pos hn ht)

theorem common_log (hn : 0 < n) (ht : 0 < T) :
    log (common n T) = scale0 n + dimHalf n * log T + rho n/T := by
  rw [common,log_div (div_pos (factorials_pos n) (Lattice.constant_pos n)).ne'
    (Turns.scale_pos hn ht).ne',Turns.scale,Fin.prod_univ_eq_prod_range
      (fun i => (i.factorial:ℝ)),← factorials]
  have hf := factorials_pos n
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_pow,log_pow,
    log_sqrt (by positivity),log_div pi_pos.ne' ht.ne',log_div (by positivity) ht.ne']
  change log _ - (log _ + ↑(n-1:ℕ)*((log π-log T)/2)
    + (Weyl.degree n:ℝ)*(log (2*π)-log T) + _) = _
  rw [scale0,Transitions.degree_real,Nat.cast_sub hn,Nat.cast_one,dimHalf,rho]
  ring

theorem sector_pos (hn : 0 < n) (ht : 0 < T) (j : ℤ) : 0 < ZR n j T := by
  let b : Fin n := ⟨0,hn⟩
  have h := MatrixHeat.density_pos hn (by positivity : 0 < π^2/T) (Transitions.scalar b j)
  rw [central b j ht] at h
  exact pos_of_mul_pos_right h ((mul_pos (common_pos hn ht) (exp_pos _)).le)

theorem normalized_formula (hn : 0 < n) (T : ℝ) :
    normalizedR n T = ((n-1).factorial:ℝ)/(2*T)^(n-1) * ZR n 1 T := by
  apply Complex.ofReal_injective
  rw [← normalized_real hn,normalized_Z hn,Z_real]
  push_cast;rfl

theorem normalized_pos (hn : 0 < n) (ht : 0 < T) : 0 < normalizedR n T := by
  rw [normalized_formula hn]
  exact mul_pos (by positivity) (sector_pos hn ht _)
end
end HeatKernel.FirstFoot.ShortTime
