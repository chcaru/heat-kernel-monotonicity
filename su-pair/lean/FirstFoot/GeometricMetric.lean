/-
Contract the derivative of a pair difference with the inverse
Gram matrix. The eliminated coordinate disappears from the result.
-/
import FirstFoot.GeometricGradient

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def inner (f : Vec n → ℂ) (x : Vec n) (A : Vec n → ℂ) :=
  (∑ i, direction (unit i) f x * A (unit i)) - direction 1 f x * A 1 / n

theorem direction_sum (f : Vec n → ℂ) (x : Vec n) :
    (∑ i, direction (unit i) f x) = direction 1 f x := by
  have hs : ∑ i : Fin n, unit i = 1 := by
    funext i
    simp [Finset.sum_apply,unit,Pi.single_apply]
  simp only [direction,← map_sum,hs]

theorem inner_diff (b i j : Fin n) (f : Vec n → ℂ) (x : Vec n) :
    inner f x (diff b i j) = direction (unit i) f x - direction (unit j) f x := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (by have := b.isLt; omega : n ≠ 0)
  simp only [inner,diff_unit,diff_ones,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true]
  split_ifs <;> simp only [direction_sum,sum_const_zero] <;> field_simp <;> ring

theorem inner_sum {ι : Type} (S : Finset ι) (f : Vec n → ℂ) (x : Vec n)
    (A : ι → Vec n → ℂ) :
    inner f x (fun v => ∑ i ∈ S, A i v) = ∑ i ∈ S, inner f x (A i) := by
  simp only [inner,mul_sum,sum_div,sum_sub_distrib]
  rw [sum_comm]

theorem inner_scale (f : Vec n → ℂ) (x : Vec n) (c : ℂ) (A : Vec n → ℂ) :
    inner f x (fun v => c * A v) = c * inner f x A := by
  simp only [inner,mul_left_comm _ c,← mul_sum,mul_div_assoc,← mul_sub]

def interaction (b : Fin n) (f : Vec n → ℂ) (x : Vec n) :=
  ∑ i, ∑ j ∈ Ioi i, (drift (chart b x i) (chart b x j):ℂ) *
    (direction (unit i) f x - direction (unit j) f x)

theorem inner_field (b : Fin n) (f : Vec n → ℂ) (x : Vec n) :
    inner f x (field b x) = interaction b f x := by
  unfold field
  rw [inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_scale,inner_diff]

theorem cross_den (b : Fin n) (f : Vec n → ℂ) (x : Vec n) (h : Regular (chart b x)) :
    cross f (den b) x = interaction b f x * den b x := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  change inner f x (fun v => direction v (den b) x) / (2*(π:ℂ)^2) = _
  simp_rw [fun v => den_direction b x v h]
  rw [inner_scale,inner_field]
  field_simp

end
end HeatKernel.FirstFoot.Geometric
