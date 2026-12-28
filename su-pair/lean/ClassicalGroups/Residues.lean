/-
Partial fractions and the first three moments for a unit step of one exponent.
-/
import ClassicalGroups.RatioBound

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → ℝ}
def A (x : ι → ℝ) (s : Finset ι) (i : ι) :=
  ∏ j ∈ s.erase i, (1 + 1/(x i-x j))

theorem A_new {i : ι} (hi : i ∉ s) (x : ι → ℝ) :
    A x (insert i s) i = ∏ j ∈ s, (1 + 1/(x i-x j)) := by rw [A,erase_insert hi]

theorem A_old {i j : ι} (hi : i ∉ s) (hj : j ∈ s) (x : ι → ℝ) :
    A x (insert i s) j = (1 + 1/(x j-x i))*A x s j := by
  rw [A,erase_insert_of_ne (show i ≠ j from fun h => hi (h ▸ hj)),
    prod_insert (by simp [hi]),A]

theorem partial_fractions (hx : Function.Injective x) (u : ℝ) (hu : ∀ i ∈ s, u ≠ x i) :
    ∏ i ∈ s, (1 + 1/(u-x i)) = 1 + ∑ i ∈ s, A x s i / (u-x i) := by
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert i s hi ih =>
    have hiu := hu i (mem_insert_self _ _)
    have hsu := fun j (hj : j ∈ s) => hu j (mem_insert_of_mem hj)
    have hsi : ∀ j ∈ s, x i ≠ x j := fun j hj => fun e => hi (hx e ▸ hj)
    have hh := ih u hsu
    rw [prod_insert hi,hh,sum_insert hi,A_new hi]
    have hz : ∏ j ∈ s, (1 + 1/(x i-x j)) = 1 + ∑ j ∈ s, A x s j/(x i-x j) := by
      exact ih _ hsi
    rw [hz,mul_add,mul_one,mul_sum,add_div,sum_div]
    have eq := sum_congr (s₁ := s) (s₂ := s) rfl (fun j hj =>
      show (1+1/(u-x i))*(A x s j/(u-x j)) =
        (A x s j/(x i-x j))/(u-x i) + A x (insert i s) j/(u-x j) by
        rw [A_old hi hj,show x j-x i = -(x i-x j) by ring]
        have h1 := sub_ne_zero.mpr hiu
        have h2 := sub_ne_zero.mpr (hsi j hj)
        have h3 := sub_ne_zero.mpr (hsu j hj)
        field_simp;ring)
    rw [eq,sum_add_distrib];ring


theorem add_point {i : ι} (hi : i ∉ s) (hx : Function.Injective x) (f g : ℝ → ℝ)
    (h : ∀ y, f (x i) - f y = (x i-y)*g y) :
    ∑ j ∈ insert i s, A x (insert i s) j * f (x j) =
      f (x i) + ∑ j ∈ s, A x s j * f (x j) + ∑ j ∈ s, A x s j * g (x j) := by
  have hsi : ∀ j ∈ s, x i ≠ x j := fun j hj => fun e => hi (hx e ▸ hj)
  rw [sum_insert hi,A_new hi,partial_fractions hx _ hsi,add_mul,one_mul,sum_mul,
    add_assoc,add_assoc,← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hn := sub_ne_zero.mpr (hsi j hj)
  rw [A_old hi hj,show x j-x i = -(x i-x j) by ring]
  field_simp
  linear_combination A x s j * (h (x j))


theorem three_moments (s : Finset ι) (hx : Function.Injective x) :
    ∑ j ∈ s, A x s j = (s.card:ℝ) ∧
    ∑ j ∈ s, A x s j*x j = ∑ j ∈ s, x j + (s.card:ℝ)*(s.card-1:ℝ)/2 ∧
    ∑ j ∈ s, A x s j*(x j)^2 = ∑ j ∈ s, (x j)^2 +
      (s.card-1:ℝ)*∑ j ∈ s, x j + (s.card:ℝ)*(s.card-1:ℝ)*(s.card-2:ℝ)/6 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h0 := add_point hi hx (fun _ => 1) (fun _ => 0) (by intro;ring)
    have h1 := add_point hi hx (fun x => x) (fun _ => 1) (by intro;ring)
    have h2 := add_point hi hx (fun x => x^2) (fun y => x i+y) (by intro;ring)
    simp only [mul_one,mul_zero,sum_const_zero,add_zero,mul_add,sum_add_distrib,
      ←sum_mul] at h0 h1 h2
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_insert (f := x) hi,
      sum_insert (f := fun j => x j^2) hi]
    rcases ih with ⟨e0,e1,e2⟩
    rw [h0,h1,h2,e2,e1,e0]
    refine ⟨by ring,by ring,by ring⟩
end
end HeatKernel.FirstFoot.Moves
