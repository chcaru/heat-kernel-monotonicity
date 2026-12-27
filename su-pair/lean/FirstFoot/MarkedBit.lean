/-
A marked Bernoulli factor and its complement at total zero.
-/
import FirstFoot.TwoTails

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable {a : ℝ} (ha : 0 < a) (q : IntegerLaw)

theorem bern_hit : (bern ha).hit q = 1/(1+a)*q.mass 0+a/(1+a)*q.mass (-1) := by
  have h := bit_eval a (fun i => q.mass (-i))
  rw [neg_zero] at h
  exact ((bern ha).hit_sum q).unique h

theorem bern_mark : (bern ha).restricted q = a/(1+a)*q.mass (-1) := by
  have h := bit_eval a (fun i => (i:ℝ)*q.mass (-i))
  simp only [Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,zero_add] at h
  refine ((bern ha).restricted_sum q).unique (h.congr_fun fun i => ?_)
  simp only [labelMass,bern]
  ring

theorem flip_hit : (bern ha).flip.hit q = 1/(1+a)*q.mass 0+a/(1+a)*q.mass 1 := by
  have h := bit_eval a (fun i => q.mass i)
  refine ((bern ha).flip.hit_sum q).unique (((Equiv.neg ℤ).hasSum_iff.mpr h).congr_fun
    fun i => ?_)
  rfl

theorem flip_mark : (bern ha).flip.restricted q = -(a/(1+a)*q.mass 1) := by
  have h := bit_eval a (fun i => (i:ℝ)*q.mass i)
  simp only [Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,zero_add] at h
  refine ((bern ha).flip.restricted_sum q).unique
    (((Equiv.neg ℤ).hasSum_iff.mpr h).neg.congr_fun fun i => ?_)
  simp only [labelMass,flip,bern,Function.comp_apply,Equiv.neg_apply,Int.cast_neg]
  ring

namespace Active

variable {u v : ℕ → IntegerLaw} (hu : Active u) (hv : Active v)

theorem hit_remove (q : IntegerLaw) (i : ℤ) :
    (hu.plus hv).law.hit q = (joinTails u v i).hit (q.plus (hu.rest hv i)) := by
  rw [hu.remove hv i,hit_plus,plus_swap _ q]

end Active

end IntegerLaw

end
end HeatKernel.FirstFoot
