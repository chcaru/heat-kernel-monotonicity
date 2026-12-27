/-
First moments on a fixed diagonal of a convolution.
-/
import FirstFoot.Bilateral
import FirstFoot.Condition

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable (p q r : IntegerLaw)

theorem restricted_conv : p.restricted q = conv p.labelMass q.mass 0 := by
  simp only [restricted,conv,zero_sub]

theorem restricted_bound : |p.restricted q| ≤ p.size := by
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm (p.restricted_sum q).summable.norm) ?_
  refine hasSum_le ?_ (p.restricted_sum q).summable.norm.hasSum p.size_sum
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (q.positive _),labelMass,abs_mul,
    abs_of_nonneg (p.positive _)]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (p.positive _)) (q.le_one _)

theorem label_plus :
    (p.plus q).labelMass = conv p.labelMass q.mass + conv p.mass q.labelMass := by
  funext n
  refine ((p.plus_sum q n).mul_left (n:ℝ)).unique ?_
  refine (((conv_sum (a := p.labelMass) p.integrable q.probability.summable n).add
    (conv_sum (b := q.labelMass) p.probability.summable q.integrable n))).congr_fun fun j => ?_
  rw [labelMass,labelMass,Int.cast_sub]
  ring

theorem restricted_plus :
    (p.plus q).restricted r = p.restricted (q.plus r) + q.restricted (p.plus r) := by
  rw [restricted_conv,restricted_conv,restricted_conv]
  change _ = conv p.labelMass (conv q.mass r.mass) 0 + conv q.labelMass (conv p.mass r.mass) 0
  have hp : Summable p.labelMass := p.integrable
  have hq : Summable q.labelMass := q.integrable
  rw [← conv_assoc hp q.probability.summable r.probability.summable,
    ← conv_assoc hq p.probability.summable r.probability.summable,conv_comm q.labelMass p.mass,
    label_plus]
  refine (conv_sum (a := conv p.labelMass q.mass + conv p.mass q.labelMass)
    ((conv_summable hp q.probability.summable).add (conv_summable p.probability.summable hq))
    r.probability.summable 0).unique ?_
  refine (((conv_sum (conv_summable hp q.probability.summable) r.probability.summable 0).add
    (conv_sum (conv_summable p.probability.summable hq) r.probability.summable 0))).congr_fun
    fun i => ?_
  simp only [Pi.add_apply,add_mul]

theorem hit_plus : (p.plus q).hit r = p.hit (q.plus r) := by
  rw [hit,hit,plus_assoc]

theorem hit_swap : p.hit q = q.hit p := by rw [hit,hit,plus_swap]

theorem restricted_point : point.restricted p = 0 := by
  apply (point.restricted_sum p).unique
  refine hasSum_zero.congr_fun fun i => ?_
  by_cases hi : i = 0 <;> simp [point,labelMass,hi]

variable {q : IntegerLaw} {u : ℕ → IntegerLaw}

theorem plus_tendsto (hu : ∀ i, Tendsto (fun n => (u n).mass i) atTop (𝓝 (q.mass i))) (j : ℤ) :
    Tendsto (fun n => (p.plus (u n)).mass j) atTop (𝓝 ((p.plus q).mass j)) := by
  refine tendsto_tsum_of_dominated_convergence p.probability.summable
    (fun i => (hu (j-i)).const_mul (p.mass i)) (Eventually.of_forall fun n i => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (p.positive _) ((u n).positive _))]
  exact mul_le_of_le_one_right (p.positive _) ((u n).le_one _)

theorem restricted_tendsto (hu : ∀ i, Tendsto (fun n => (u n).mass i) atTop (𝓝 (q.mass i))) :
    Tendsto (fun n => p.restricted (u n)) atTop (𝓝 (p.restricted q)) := by
  refine tendsto_tsum_of_dominated_convergence p.integrable.abs
    (fun i => (hu (-i)).const_mul (p.labelMass i)) (Eventually.of_forall fun n i => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((u n).positive _)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((u n).le_one _)

theorem restricted_limit (hu : ∀ i, Tendsto (fun n => (u n).mass i) atTop (𝓝 (q.mass i))) :
    Tendsto (fun n => (u n).restricted p) atTop (𝓝 (q.restricted p)) := by
  rw [restricted_flip]
  exact (p.restricted_tendsto hu).neg.congr fun _ => (restricted_flip _ _).symm

end IntegerLaw

end
end HeatKernel.FirstFoot
