/-
The moving, centered moments give Laurent series with a common sign character.
-/
import FirstFoot.GaussSign

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {t : ℝ}

theorem Represents.one : Represents (fun _ _ _ => 1) := by
  let a : Coeff := fun j => if j = 0 then 1 else 0
  have h : Rapid a := by
    intro x
    refine (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable.congr fun j => ?_
    by_cases hj : j = 0 <;> simp [hj,stretch,a]
  refine ⟨Series.const a h,fun σ y x => ?_⟩
  change (1:ℝ) = value 0 (signed σ a) x
  simp [Wronskians.value,series_real,totalSum,stretch,signed,wave,a,mul_ite]

theorem Represents.sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ → ℝ → ℝ)
    (h : ∀ i, Represents (F i)) :
    Represents (fun σ y x => ∑ i ∈ s, F i σ y x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty,zero_mul] using Represents.one.scale 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

theorem shift_atom (k σ : ℕ) (y t x : ℝ) (j : ℤ) :
    stretch x (signed σ (fun i => atom 0 k i y t 0)) j =
      exp (-(y*x))*atom σ k j y t x := by
  have h : wave 0 j = 1 := by simp [wave]
  rw [stretch,signed,atom,atom,h,one_mul,mul_zero,add_zero]
  rw [exp_add,add_mul,exp_add,exp_neg]
  field_simp

def kernel (k : ℕ) (t : ℝ) : Curve := fun y j => atom 0 k j y t 0

theorem tame_kernel (k : ℕ) (ht : 0 < t) : Tame (kernel k t) := by
  intro R x
  let b := max R |x|
  refine ⟨_,(envelope_sum k t b).mul_left (exp (R*|x|)),fun j y hy => ?_⟩
  have he : stretch x (kernel k t y) j = exp (-(y*x))*atom 0 k j y t x := by
    simpa only [stretch,signed,wave,zero_mul,pow_zero,one_mul,kernel] using shift_atom k 0 y t x j
  rw [he,norm_mul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
  have hh : -(y*x) ≤ R*|x| := by
    exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
  exact mul_le_mul (exp_le_exp.mpr hh)
    (estimate _ _ _ ht le_rfl (hy.trans (le_max_left _ _)) (le_max_right _ _))
    (norm_nonneg _) (exp_pos _).le

def factor (k : ℕ) (ht : 0 < t) : Series where
  f := kernel k t
  d y j := act t 0 (fun i => kernel i t y j) k
  bound := tame_kernel k ht
  bound_d := by
    have h := ((tame_kernel (k-1) ht).scale (k:ℝ)).add
      ((tame_kernel (k+1) ht).scale (-(2*t)))
    simp only [act,zero_mul,add_zero]
    convert h using 1
    funext y j
    simp [sub_eq_add_neg]
  deriv j y := atom_turn 0 k j y t 0

theorem moment_rep (k : ℕ) (ht : 0 < t) :
    Represents (fun σ y x => exp (-(y*x))*moment σ k y t x) := by
  refine ⟨factor k ht,fun σ y x => ?_⟩
  dsimp only
  rw [Wronskians.value,series_real,sub_zero,Complex.ofReal_re,totalSum,moment,← tsum_mul_left]
  exact tsum_congr fun j => (shift_atom k σ y t x j).symm

end Gaussian

end
end HeatKernel.FirstFoot
