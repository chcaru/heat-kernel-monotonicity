/-
The parity correction from a scalar logarithm exactly cancels the twist in the centered coefficients.
-/
import ClassicalGroups.CenterExpansion
import FirstFoot.LatEdges

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

def single (b : Fin n) (j : ℤ) := fun i => if i = b then j else 0

theorem single_sum (b : Fin n) (j : ℤ) : ∑ i, single b j i = j := by simp [single]

theorem lift_neg (b : Fin n) (j : ℤ) :
    Transitions.lift b (-j) = move (fun _ => -(j:ℝ)/n) (single b j) := by
  unfold Transitions.lift single
  simp

theorem negative_move (b : Fin n) (j : ℤ) :
    Transitions.lift b (-j) = - Transitions.lift b j := by
  ext i
  by_cases h : i = b <;> simp [h,Transitions.lift,move] <;> ring

theorem central_shift (b : Fin n) (j : ℤ) :
    Lattice.recenter (Transitions.lift b (-j)) (single b j) ((j:ℝ)/n) = 0 := by
  ext i
  rw [lift_neg,Lattice.recenter,move,Pi.zero_apply]
  ring

theorem shifted_orders (b : Fin n) (j : ℤ) :
    orders (Transitions.lift b (-j)) = orders (0:Vec n) := by
  rw [lift_neg,orders_move,orders_const]
  exact (orders_const _).symm

theorem twist (hn : 0 < n) (j : ℤ) : ((-1:ℝ)^j)^(n-1) = Gaussian.wave (n+1) j := by
  have h : (-1:ℝ)^j = (-1:ℝ)^j.natAbs := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases le_total 0 j with he|he
    · rw [abs_of_nonneg he]
    rw [abs_of_nonpos he,zpow_neg,← inv_zpow,inv_neg,inv_one]
  rw [h,← pow_mul,Gaussian.wave,mul_comm]
  have he : n+1 = n-1+2 := by omega
  rw [he,add_mul,pow_add,pow_mul (-1:ℝ) 2]
  norm_num

theorem shifted_normal (b : Fin n) (j : ℤ) :
    normal (Transitions.lift b (-j)) = Gaussian.wave (n+1) j * Lattice.constant n := by
  rw [lift_neg,← normal_const n (-(j:ℝ)/n),normal,normal,factors,orders_move,sine_move,
    single_sum,twist (Fin.pos b)]
  rw [factors,mul_left_comm]

theorem shifted_level (b : Fin n) (j : ℤ) (ht : 0 < T) :
    Weyl.levels T (Transitions.lift b (-j)) 0 =
      exp (T*(j:ℝ)^2/n) * Weyl.levels T (0:Vec n) j := by
  have hh : Lattice.Expansion 0 (orders (Transitions.lift b (-j))) T
      (Lattice.recenter (Transitions.lift b (-j)) (single b j) ((j:ℝ)/n))
      (Weyl.levels T (0:Vec n)) := by
    rw [central_shift,shifted_orders]
    intro x
    simpa only [sum_const_zero,Pi.zero_apply,add_zero] using!
      Weyl.level_expansion (u := (0:Vec n)) ht (by simp) x
  have hp := project ht (lift_sum b (-j)) hh
  have hl := Weyl.level_expansion ht (lift_sum b (-j))
  have eq : reduced n 0 T ((j:ℝ)/n) (∑ i, single b j i) (Weyl.levels T (0:Vec n)) =
      Weyl.levels T (Transitions.lift b (-j)) := by
    refine determine (c := 0) (fun x => (hp x).summable) (fun x => (hl x).summable) fun x => ?_
    simp only [Wronskians.value,series_real,Complex.ofReal_re,sub_zero,totalSum,
      (hp x).tsum_eq,(hl x).tsum_eq,Weyl.momentDet]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos b).ne'
  have he : (n:ℝ)*(T*((j:ℝ)/n)^2) = T*(j:ℝ)^2/n := by field_simp
  rw [← eq,single_sum]
  simp [reduced,Gaussian.wave,he]
end
end HeatKernel.FirstFoot.Winding
