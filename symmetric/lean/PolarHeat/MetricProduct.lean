/-
Each coordinate of every minimizing metric segment in a Riemannian product minimizes.
-/
import PolarHeat.Segment
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y]

structure MetricProduct (Y : Type*) [MetricSpace Y] (X : ι → Type*) [∀ i, MetricSpace (X i)] where
  e : Y ≃ (∀ i, X i)
  pythagoras : ∀ x y, dist x y ^ 2 = ∑ i, dist (e x i) (e y i) ^ 2

namespace MetricProduct

variable (P : MetricProduct Y X) {g : ℝ → Y} {s t : ℝ}

private lemma residual {Z : Type*} [MetricSpace Z] (a x b : Z) (ht : 0 ≤ t) :
    (dist a x - t * dist a b)^2 ≤ (1-t) * dist a x ^ 2 + t * dist x b ^ 2 -
      t*(1-t)*dist a b ^ 2 := by
  have h := abs_dist_sub_le x b a
  rw [dist_comm x a,dist_comm b a] at h
  have hp := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr h
  rw [sq_abs] at hp
  linarith [mul_le_mul_of_nonneg_left hp ht]

theorem start (hg : Segment g) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    dist (P.e (g 0) i) (P.e (g t) i) = t * dist (P.e (g 0) i) (P.e (g 1) i) := by
  let d (a b : ℝ) (j : ι) := dist (P.e (g a) j) (P.e (g b) j)
  let f (j : ι) := (1-t) * d 0 t j ^ 2 + t * d t 1 j ^ 2 - t*(1-t)*d 0 1 j ^ 2
  have hp (j : ι) : (d 0 t j - t*d 0 1 j)^2 ≤ f j := residual _ _ _ ht.1
  have hz : ∑ j, f j = 0 := by
    unfold f d
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
      ← P.pythagoras,← P.pythagoras,← P.pythagoras,
      hg 0 (by simp) _ ht,hg _ ht 1 (by simp),zero_sub,abs_neg,abs_of_nonneg ht.1,
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => (sq_nonneg _).trans (hp j))).mp hz i
    (mem_univ _)
  have ha := (hp i).trans_eq he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (ha.antisymm (sq_nonneg _)))

theorem project (hg : Segment g) (i : ι) : Segment (fun t => P.e (g t) i) := by
  intro s hs t ht
  let d (a b : ℝ) (j : ι) := dist (P.e (g a) j) (P.e (g b) j)
  have hb (j : ι) : |s-t| * d 0 1 j ≤ d s t j := by
    have h := abs_dist_sub_le (P.e (g s) j) (P.e (g t) j) (P.e (g 0) j)
    rw [dist_comm _ (P.e (g 0) j),dist_comm (P.e (g t) j) (P.e (g 0) j),
      P.start hg hs,P.start hg ht,← sub_mul,abs_mul,abs_of_nonneg dist_nonneg] at h
    exact h
  let f (j : ι) := d s t j ^ 2 - (|s-t| * d 0 1 j)^2
  have hf (j : ι) (_ : j ∈ (univ : Finset ι)) : 0 ≤ f j :=
    sub_nonneg.mpr ((sq_le_sq₀ (mul_nonneg (abs_nonneg _) dist_nonneg) dist_nonneg).mpr (hb j))
  have hz : ∑ j, f j = 0 := by
    unfold f d
    simp only [mul_pow,sum_sub_distrib,← mul_sum,← P.pythagoras,hg _ hs _ ht,sub_self]
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hf).mp hz i (mem_univ _)))

end MetricProduct
end
end PolarHeat
