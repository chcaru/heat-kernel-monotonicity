/-
Test even predicates exactly on the short, double, and off-diagonal roots.
-/
import PolarHeat.RootLattices
import PolarHeat.SignedCases

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


structure Family (r s l m : ℝ) (f : Fin (n+1) → V) (R : ι → Factor V) : Prop
    extends Chart r f, Range n s l m where
  short : 0 ≤ s
  long : 0 ≤ l
  middle : 0 < m
  rows : Rows R (rescale r ∘ f) s l m

def Occurs (f : Fin (n+1) → V) (r s l : ℝ) (P : V → Prop) :=
  (0 < s → ∀ i, P (rescale r (f i))) ∧
  (0 < l → ∀ i, P ((2:ℝ) • rescale r (f i))) ∧
  ∀ i j, i ≠ j → P (rescale r (f i - f j)) ∧ P (rescale r (f i + f j))

open RootTest

omit [InnerProductSpace ℝ V] in
lemma row_check {P : V → Prop} {d : Fin (n+1) → V} :
    (∑ i, ∑ j, if i = j then 0 else pair (miss P) (d i) (d j)) = 0 ↔
      ∀ i j, i ≠ j → P (d i-d j) ∧ P (d i+d j) := by
  have hp (i j) : 0 ≤ if i = j then 0 else pair (miss P) (d i) (d j) := by
    split
    · exact le_rfl
    exact add_nonneg (ge _ _) (ge _ _)
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hp i j)]
  simp [sum_eq_zero_iff_of_nonneg (fun j _ => hp _ j),ite_eq_left_iff,pairs]

lemma times_zero {x a : ℝ} (ha : 0 ≤ a) : a*x = 0 ↔ (0 < a → x = 0) := by
  rw [mul_eq_zero]
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  simp [h,h.ne']

theorem Family.check (h : Family r s l m f R) (hs : Simple R) {P : V → Prop} (hp : RootTest P) :
    (∀ k, P (R k).a) ↔ Occurs f r s l P := by
  let d := rescale r ∘ f
  have hv (i j) : 0 ≤ if i = j then 0 else pair (miss P) (d i) (d j) := by
    split
    · exact le_rfl
    exact add_nonneg (ge _ _) (ge _ _)
  rw [RootTest.check hs,h.rows _ hp.even,
    add_eq_zero_iff_of_nonneg
      (add_nonneg (mul_nonneg h.short (sum_nonneg fun i _ => ge _ _))
        (mul_nonneg h.long (sum_nonneg fun i _ => ge _ _)))
      (mul_nonneg (half_pos h.middle).le (sum_nonneg fun i _ => sum_nonneg fun j _ => hv i j)),
    add_eq_zero_iff_of_nonneg (mul_nonneg h.short (sum_nonneg fun i _ => ge _ _))
      (mul_nonneg h.long (sum_nonneg fun i _ => ge _ _)),
    times_zero h.short,times_zero h.long,mul_eq_zero,or_iff_right (half_pos h.middle).ne',
    row_check,RootTest.all,RootTest.all,and_assoc]
  simp only [Occurs,d,rescale,Function.comp_apply,smul_add,smul_sub]
end
end PolarHeat.ClassicalType
