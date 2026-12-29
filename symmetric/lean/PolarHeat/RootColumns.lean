/-
Dominant frequencies bound the linear part of the dispersion by an absolute column sum.
-/
import PolarHeat.FundamentalWeight

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic


lemma compare_column (hr : 0 < r) (ho : ∀ l ∈ B, ∀ j, 0 ≤ l j) (hd : ∀ j,0 ≤ mark a x j)
    (hi : 1 ≤ mark a x i) :
    (column B i:ℝ)/r ≤ (B.map fun l => |⟪x,rescale r (combine a l)⟫|).sum := by
  induction B with
  | nil => simp [column]
  | cons l B ih =>
    have hj : ∀ k,0 ≤ (l k:ℝ) := fun k => by exact_mod_cast ho l List.mem_cons_self k
    have hg : (l i:ℝ) ≤ ⟪x,combine a l⟫ := by
      simp only [combine,inner_sum,real_inner_smul_right]
      exact (le_mul_of_one_le_right (hj i) hi).trans
        (single_le_sum (f := fun k => (l k:ℝ)*mark a x k)
        (fun k _ => mul_nonneg (hj k) (hd k)) (mem_univ i))
    rw [show column (l::B) i = l i + column B i from rfl,Int.cast_add,add_div,
      List.map_cons,List.sum_cons]
    apply add_le_add _ (ih (fun u hu => ho u (List.mem_cons_of_mem _ hu)))
    apply le_trans _ (le_abs_self _)
    rw [rescale,real_inner_smul_right,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hg hr.le

lemma Frame.exact_column (h : Frame r a w) (ho : ∀ l ∈ B, ∀ j,0 ≤ l j) (i : Fin n) :
    (B.map fun l => |⟪weight r w i,rescale r (combine a l)⟫|).sum = (column B i:ℝ)/r := by
  induction B with
  | nil => simp [column]
  | cons l B ih =>
    have hp : 0 ≤ (l i:ℝ) := by exact_mod_cast ho l List.mem_cons_self i
    rw [show column (l::B) i = l i + column B i from rfl,Int.cast_add,add_div,List.map_cons,
      List.sum_cons,ih (fun u hu => ho u (List.mem_cons_of_mem _ hu))]
    congr 1
    rw [weight,rescale,rescale,real_inner_smul_left,real_inner_smul_right,real_inner_comm,
      h.combination,mul_comm (l i:ℝ) r,inv_mul_cancel_left₀ h.pos.ne',inv_mul_eq_div,abs_of_nonneg
        (div_nonneg hp h.pos.le)]

lemma Frame.cost (h : Frame r a w) (ho : ∀ l ∈ B, ∀ j,0 ≤ l j)
    (hh : Rows r m a B R) (i : Fin n) :
    linearCost R (weight r w i) = m*((column B i:ℝ)/r) := by
  rw [linearCost,hh _ (fun x => by simp),h.exact_column ho]
end
end PolarHeat.Exceptional
