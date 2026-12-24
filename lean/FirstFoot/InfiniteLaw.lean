/-
An infinite convolution is determined by its finite stages.
-/
import FirstFoot.LimitLaw
import FirstFoot.Likelihood

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable {f g : ℕ → IntegerLaw} {p q : IntegerLaw}

theorem Converges.unique (hp : Converges f p) (hq : Converges f q) : p.mass = q.mass :=
  funext fun i => tendsto_nhds_unique (hp.entries i) (hq.entries i)

theorem Converges.positive (hp : Converges f p) {i : ℤ} {n : ℕ}
    (h : 0 < (f n).mass i) : 0 < p.mass i := by
  obtain ⟨C,hC,he⟩ := hp.bound
  exact pos_of_mul_pos_right (h.trans_le (he n i)) hC.le

theorem Converges.mean (hp : Converges f p) :
    Tendsto (fun n => (f n).mean) atTop (𝓝 p.mean) := by
  obtain ⟨C,hC,he⟩ := hp.bound
  refine tendsto_tsum_of_dominated_convergence (p.size_sum.summable.mul_left C)
    (fun j : ℤ => (hp.entries j).const_mul (j:ℝ)) (Eventually.of_forall fun n j => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((f n).positive _),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (he n j) (abs_nonneg _)

theorem Converges.pf (hp : Converges f p) (hf : ∀ n, PF (f n)) : PF p := by
  intro k l hkl
  exact Below.limit (fun i => hp.entries (i-k)) (fun i => hp.entries (i-l)) fun n => hf n k l hkl

theorem Converges.matched (hp : Converges f p) (hq : Converges g q)
    (h : ∀ n, Matched (f n) (g n)) : Matched p q :=
  ⟨hp.pf (fun n => (h n).lower),hq.pf (fun n => (h n).upper),
    Below.limit hp.entries hq.entries fun n => (h n).order⟩

namespace Active

variable (h : Active f)

def law : IntegerLaw := h.exists_limit.choose

theorem conv : Converges (partialLaw f) h.law := h.exists_limit.choose_spec

theorem mass_zero : 0 < h.law.mass 0 := h.conv.positive (n := 0) (by simp [partialLaw,point])

theorem mean : Tendsto (fun n => ∑ i ∈ range n, (f i).mean) atTop (𝓝 h.law.mean) := by
  refine h.conv.mean.congr fun n => ?_
  induction n with
  | zero =>
    rw [sum_range_zero,partialLaw,IntegerLaw.mean]
    have hz (j : ℤ) : (j:ℝ)*point.mass j = 0 := by
      by_cases hj : j = 0 <;> simp [point,hj]
    simp only [hz,tsum_zero]
  | succ n ih => rw [partialLaw,mean_plus,ih,sum_range_succ]

theorem matched (hg : Active g) (hm : ∀ i, Matched (f i) (g i)) :
    Matched h.law hg.law := by
  refine h.conv.matched hg.conv fun n => ?_
  induction n with
  | zero => exact Matched.point
  | succ n ih => exact ih.plus (hm n)

end Active

end IntegerLaw

end
end HeatKernel.FirstFoot
