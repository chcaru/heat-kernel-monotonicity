/-
First absolute moments under convolution and the cost of a nonzero label.
-/
import FirstFoot.Convolution

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable (p q : IntegerLaw)

def size := ∑' j : ℤ, |(j:ℝ)| * p.mass j

theorem size_sum : HasSum (fun j : ℤ => |(j:ℝ)| * p.mass j) p.size := by
  apply Summable.hasSum
  exact p.integrable.abs.congr fun j => by rw [abs_mul,abs_of_nonneg (p.positive j)]

theorem size_nonneg : 0 ≤ p.size :=
  p.size_sum.nonneg fun j => mul_nonneg (abs_nonneg _) (p.positive j)

theorem size_flip : p.flip.size = p.size := by
  refine p.flip.size_sum.unique (((Equiv.neg ℤ).hasSum_iff.mpr p.size_sum).congr_fun fun j => ?_)
  simp [flip]

theorem size_point : point.size = 0 := by
  refine point.size_sum.unique (hasSum_zero.congr_fun fun j => ?_)
  simp only [point]
  split
  next h => simp [h]
  ring

theorem move_cost : 1-p.mass 0 ≤ p.size := by
  refine hasSum_le ?_ (p.probability.sub (hasSum_ite_eq (0:ℤ) (p.mass 0))) p.size_sum
  intro i
  split
  next h => simp [h]
  next hi =>
    have hz : (1:ℝ) ≤ |(i:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |i| by rw [le_abs]; omega)
    simpa only [sub_zero,one_mul] using mul_le_mul_of_nonneg_right hz (p.positive i)

theorem size_plus : (p.plus q).size ≤ p.size + q.size := by
  have hp := sum_prod_real p.size_sum q.probability
  have hq := sum_prod_real p.probability q.size_sum
  rw [mul_one] at hp
  rw [one_mul] at hq
  have hs := hp.add hq
  let f := fun z : ℤ × ℤ => |((z.1+z.2:ℤ):ℝ)| * (p.mass z.1*q.mass z.2)
  have h (z : ℤ × ℤ) : f z ≤ |(z.1:ℝ)| * p.mass z.1*q.mass z.2 +
      p.mass z.1*(|(z.2:ℝ)| * q.mass z.2) := by
    unfold f
    rw [Int.cast_add]
    linarith only [mul_le_mul_of_nonneg_right (abs_add_le (z.1:ℝ) (z.2:ℝ))
      (mul_nonneg (p.positive z.1) (q.positive z.2))]
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun z => mul_nonneg (abs_nonneg _) (mul_nonneg (p.positive z.1) (q.positive z.2))) h hs.summable
  have hg (n : ℤ) : HasSum (fun i => f (i,n-i)) (|(n:ℝ)| * (p.plus q).mass n) := by
    refine ((p.plus_sum q n).mul_left |(n:ℝ)|).congr_fun fun i => ?_
    simp [f]
  rw [(p.plus q).size_sum.unique (sum_diagonal hf.hasSum hg)]
  exact hasSum_le h hf.hasSum hs

end IntegerLaw

end
end HeatKernel.FirstFoot
