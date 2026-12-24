/-
Bilateral convolution of integer probability laws with a finite first
absolute moment. All diagonals are summed by reindexing the full series.
-/
import FirstFoot.IntegerLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


def diagonal : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (z.2,z.1-z.2)
  invFun z := (z.1+z.2,z.1)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

theorem sum_diagonal {E : Type*} [NormedAddCommGroup E] {f : ℤ × ℤ → E} {g : ℤ → E}
    {s : E} (hs : HasSum f s) (hg : ∀ n, HasSum (fun i => f (i,n-i)) (g n)) :
    HasSum g s :=
  (diagonal.hasSum_iff.mpr hs).prod_fiberwise hg

def conv (a b : ℤ → ℝ) (n : ℤ) := ∑' i : ℤ, a i*b (n-i)

theorem sum_prod_real {a b : ℤ → ℝ} {x y : ℝ} (ha : HasSum a x) (hb : HasSum b y) :
    HasSum (fun z : ℤ × ℤ => a z.1*b z.2) (x*y) := by
  apply ha.mul hb
  exact summable_norm_iff.mp (ha.summable.norm.mul_norm hb.summable.norm)

namespace IntegerLaw

variable (p q : IntegerLaw)

theorem le_one (j : ℤ) : p.mass j ≤ 1 := by
  rw [← p.probability.tsum_eq]
  exact p.probability.summable.le_tsum j fun k _ => p.positive k

theorem row_sum (j : ℤ) :
    HasSum (fun i => p.mass i * q.mass (j-i)) (conv p.mass q.mass j) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (p.positive _) (q.positive _))
    (fun i => mul_le_of_le_one_right (p.positive _) (q.le_one _)) p.probability.summable

theorem conv_prob : HasSum (conv p.mass q.mass) 1 := by
  have h := p.probability.mul q.probability
    (p.probability.summable.mul_of_nonneg q.probability.summable p.positive q.positive)
  rw [one_mul] at h
  exact sum_diagonal h (p.row_sum q)

theorem conv_mean :
    HasSum (fun j : ℤ => j * conv p.mass q.mass j) (p.mean+q.mean) := by
  have hp := sum_prod_real p.integrable.hasSum q.probability
  have hq := sum_prod_real p.probability q.integrable.hasSum
  rw [mul_one] at hp
  rw [one_mul] at hq
  refine sum_diagonal (hp.add hq) fun j => ?_
  refine ((p.row_sum q j).mul_left (j:ℝ)).congr_fun fun i => ?_
  simp only [Int.cast_sub]
  ring

def plus : IntegerLaw where
  mass := conv p.mass q.mass
  positive j := (p.row_sum q j).nonneg (fun _ => mul_nonneg (p.positive _) (q.positive _))
  probability := p.conv_prob q
  integrable := (p.conv_mean q).summable

theorem plus_sum (j : ℤ) :
    HasSum (fun i => p.mass i * q.mass (j-i)) ((p.plus q).mass j) := p.row_sum q j

theorem mean_plus : (p.plus q).mean = p.mean + q.mean := (p.conv_mean q).tsum_eq

theorem plus_comm (j : ℤ) : (p.plus q).mass j = (q.plus p).mass j := by
  refine (p.plus_sum q j).unique (((Equiv.subLeft j).hasSum_iff.mpr (q.plus_sum p j)).congr_fun
    fun i => ?_)
  simp only [Function.comp_apply,Equiv.subLeft_apply,sub_sub_cancel,mul_comm]

theorem plus_lower (i j : ℤ) : p.mass i * q.mass j ≤ (p.plus q).mass (i+j) := by
  have h := p.plus_sum q (i+j)
  have h' := h.summable.le_tsum i (fun k _ => mul_nonneg (p.positive _) (q.positive _))
  rwa [h.tsum_eq,add_sub_cancel_left] at h'

def flip : IntegerLaw where
  mass j := p.mass (-j)
  positive j := p.positive _
  probability := (Equiv.neg ℤ).hasSum_iff.mpr p.probability
  integrable := by
    refine ((Equiv.neg ℤ).summable_iff.mpr p.integrable).neg.congr fun j => ?_
    simp

def point : IntegerLaw where
  mass j := if j = 0 then 1 else 0
  positive j := by split <;> norm_num
  probability := hasSum_ite_eq (0:ℤ) (1:ℝ)
  integrable := by
    refine summable_zero.congr fun j => ?_
    split
    next hj => simp [hj]
    ring

end IntegerLaw

end
end HeatKernel.FirstFoot
