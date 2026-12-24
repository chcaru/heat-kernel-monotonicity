/-
The bilateral tail identity for the first moment. Absolute summability
is proved before the order of the two integer sums is changed.
-/
import FirstFoot.Reduction
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

structure IntegerLaw where
  mass : ℤ → ℝ
  positive : ∀ j, 0 ≤ mass j
  probability : HasSum mass 1
  integrable : Summable fun j => j * mass j

namespace IntegerLaw

variable (p : IntegerLaw)

def mean := ∑' j, j * p.mass j

def cdf (i : ℤ) := ∑' j, (if j ≤ i then p.mass j else 0)

private def staircase (q : ℤ × ℤ) :=
  (if 0 ≤ q.2 then (1:ℝ) else 0) * p.mass q.1 -
    (if q.1 ≤ q.2 then p.mass q.1 else 0)

private theorem interval {f : ℤ → ℝ} {x : ℝ} (a b : ℤ) (hab : a ≤ b)
    (h : ∀ i, f i = if i ∈ Ico a b then x else 0) :
    HasSum f (((b-a:ℤ):ℝ) * x) ∧ HasSum (fun i => |f i|) |((b-a:ℤ):ℝ) * x| := by
  have hv (y : ℝ) : HasSum (fun i => if i ∈ Ico a b then y else 0) (((b-a:ℤ):ℝ) * y) := by
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := Ico a b)
      (f := fun i => if i ∈ Ico a b then y else 0) (fun i hi => if_neg hi)
    rw [sum_congr rfl (g := fun _ => y) (fun _ hi => if_pos hi), sum_const, Int.card_Ico,
      nsmul_eq_mul, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hab)] at hs
    exact hs
  refine ⟨(hv x).congr_fun h, ?_⟩
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ ((b-a:ℤ):ℝ) by exact_mod_cast sub_nonneg.mpr hab)]
  refine (hv |x|).congr_fun fun i => ?_
  rw [h]
  split <;> simp

private theorem rows (j : ℤ) :
    HasSum (fun i => p.staircase (j,i)) (j*p.mass j) ∧
    HasSum (fun i => |p.staircase (j,i)|) |j*p.mass j| := by
  rcases le_total 0 j with hj|hj
  · have h : ∀ i, p.staircase (j,i) = if i ∈ Ico 0 j then p.mass j else 0 := by
      intro i
      simp only [staircase, mem_Ico]
      split_ifs <;> first | omega | ring
    simpa only [sub_zero] using interval 0 j hj h
  · have h : ∀ i, p.staircase (j,i) = if i ∈ Ico j 0 then -p.mass j else 0 := by
      intro i
      simp only [staircase, mem_Ico]
      split_ifs <;> first | omega | ring
    simpa only [zero_sub, Int.cast_neg, neg_mul_neg] using interval j 0 hj h

private theorem columns (i : ℤ) : HasSum (fun j => p.staircase (j,i))
    ((if 0 ≤ i then (1:ℝ) else 0) - p.cdf i) := by
  have hm : Summable fun j => if j ≤ i then p.mass j else 0 := by
    refine (p.probability.summable.indicator (Set.Iic i)).congr fun j => ?_
    simp [Set.indicator]
  simpa only [mul_one, staircase, cdf] using (p.probability.mul_left (if 0 ≤ i then (1:ℝ) else 0)).sub hm.hasSum

theorem tails : HasSum (fun i : ℤ => (if 0 ≤ i then (1:ℝ) else 0) - p.cdf i) p.mean := by
  have hs : Summable p.staircase := by
    refine summable_abs_iff.mp ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun j => (p.rows j).2.summable, ?_⟩)
    exact p.integrable.abs.congr fun j => (p.rows j).2.tsum_eq.symm
  have ht : HasSum p.staircase p.mean := by
    rw [← show ∑' q, p.staircase q = p.mean by
      rw [hs.tsum_prod, mean]
      exact tsum_congr fun j => (p.rows j).1.tsum_eq]
    exact hs.hasSum
  exact ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr ht).prod_fiberwise p.columns

theorem tailMean_eq : tailMean p.cdf = p.mean := p.tails.tsum_eq

end IntegerLaw

end
end HeatKernel.FirstFoot
