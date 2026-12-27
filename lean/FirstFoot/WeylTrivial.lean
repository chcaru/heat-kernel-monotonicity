/-
The staircase is the trivial character. Its centered exponent is
zero for the metric used here.
-/
import FirstFoot.WeylDensity

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem character_trivial (hu : ∑ i, u i = 0) :
    character u (staircase n) = 1 := by
  rw [character_ratio hu,div_self (denominator_ne hu)]

theorem dimension_trivial (n : ℕ) : dimension (staircase n) = 1 := by
  rw [← character_origin,character_trivial (by simp)]

theorem stair_sums (n : ℕ) :
    (∑ i, (staircase n i:ℝ)) = n*((n:ℝ)-1)/2 ∧
    squares (staircase n) = n*((n:ℝ)-1)*(2*(n:ℝ)-1)/6 := by
  simp only [squares,staircase,Int.cast_natCast,
    Lattice.reverse_sum (fun k => (k:ℝ)) n,Lattice.reverse_sum (fun k => (k:ℝ)^2) n]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ,ih.1,ih.2,Nat.cast_succ]
    constructor <;> ring

theorem casimir_trivial (hn : 0 < n) : casimir (staircase n) = 0 := by
  rw [casimir,Int.cast_sum,(stair_sums n).1,(stair_sums n).2,rhoSq]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [h]
  ring

end
end HeatKernel.FirstFoot.Weyl
