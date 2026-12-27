/-
The sum of squared column angles is bounded by squared intrinsic
distance in any fixed basis. A saturated diagonal forces all
other entries of a unitary matrix to vanish.
-/
import SmallRanks.Basis
import SmallRanks.Angles

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians MetricHeat
variable {n : ℕ} {u : Vec n} {d : ℕ} {B : Fin d → Mat n} {A : Mat n}

def columnSum (M : Mat n) := ∑ i, angle (M i i) ^ 2

theorem column_bound (hn : 0 < n) (h : Axes B) (a b : SU n) (U : unitary (Mat n)) :
    columnSum (view U (a⁻¹*b)) ≤ h.space.dist a b ^ 2 := by
  letI := h.space.toPseudoMetricSpace
  obtain ⟨g,hl,h0,h1⟩ := view_length hn h a b U
  let M := view U (a⁻¹*b)
  let f := fun i => angle (M i i)
  let D := columnSum M
  have hd : 0 ≤ h.space.dist a b := dist_nonneg
  by_contra! hc
  have hD : 0 < D := (sq_nonneg _).trans_lt hc
  obtain ⟨R,hr,hR⟩ := exists_between (Real.lt_sqrt_of_sq_lt (show h.space.dist a b ^ 2 < D from hc))
  have hh := hl.angle_bound hr f 0
  rw [h0,h1,weighted_start,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hh
  have hv : angles f 1 (rotate 0 M) = D := by
    simp only [angles,rotate,Matrix.of_apply,neg_zero,Turns.turn,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,one_mul,f,angle,D,columnSum,sq]
  rw [hv] at hh
  change D ≤ √(D*R^2) at hh
  have hs := pow_le_pow_left₀ hD.le hh 2
  rw [Real.sq_sqrt (mul_nonneg hD.le (sq_nonneg _)),sq D] at hs
  have hb := le_of_mul_le_mul_left hs hD
  nlinarith [Real.sq_sqrt hD.le,hd.trans_lt hr]

theorem column_le (hA : A ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) (i : Fin n) :
    Complex.normSq (A i i) ≤ 1 :=
  (single_le_sum (f := fun j => Complex.normSq (A j i))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)).trans_eq (unit_column hA i)

theorem column_diagonal (hA : A ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (he : ∀ i, A i i = phase (u i)) : A = point u := by
  ext i j : 1
  by_cases hij : i = j
  · subst i; rw [point,Matrix.diagonal_apply_eq];exact he j
  rw [point,Matrix.diagonal_apply_ne _ hij]
  have h1 := unit_column hA j
  rw [← sum_erase_add _ _ (mem_univ j),he j,Turns.phase_norm,add_eq_right] at h1
  have h0 := (sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (A k j))).mp
    h1 i (mem_erase.mpr ⟨hij,mem_univ _⟩)
  exact Complex.normSq_eq_zero.mp h0

theorem phase_angle (s : ℝ) : phase s = Turns.turn (2*π*s) := by
  unfold phase Turns.turn
  push_cast
  congr 1
  ring

theorem column_energy (hA : A ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hθ : ∀ i, |2*π*u i| < π) (i : Fin n) :
    (2*π*u i)^2 ≤ 2*(angle (A i i)^2 + angle ((star A * point u) i i)^2) := by
  rw [point,Matrix.mul_diagonal,Matrix.star_apply,Complex.star_def,Function.comp_apply,phase_angle]
  exact angle_energy (column_le hA i) (hθ i)

end
end HeatKernel.FirstFoot.SmallRanks
