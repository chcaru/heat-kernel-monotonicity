/-
A comparison of two sums of kernels integrated against all trace
powers implies the comparison at the pole. Only the values of the
kernels enter this step.
-/
import SmallRanks.Peak

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open MeasureTheory

variable {n : ℕ} {t : ℝ}

def weighted (hn : 0 < n) (k : ℕ) (t : ℝ) (a : SU n) :=
  action hn (fun x => bump x ^ k) t a

theorem subtract_integrals (hn : 0 < n) (ht : 0 < t) (a b c d : SU n) (k : ℕ) :
    (∫ x, (heat t a x + heat t b x - (heat t c x + heat t d x)) * bump x^k ∂haar hn) =
      weighted hn k t a + weighted hn k t b - (weighted hn k t c + weighted hn k t d) := by
  have hi (a : SU n) : Integrable (fun x => heat t a x * bump x^k) (haar hn) :=
    haar_integrable hn (((density_cont hn ht).comp (continuous_const.mul continuous_id)).mul
      (bump_cont.pow k))
  simp only [sub_mul,add_mul,weighted,action]
  rw [integral_sub ((hi a).fun_add (hi b)) ((hi c).fun_add (hi d)),
    integral_add (hi a) (hi b),integral_add (hi c) (hi d)]

theorem heat_at_one (hn : 0 < n) (ht : 0 < t) (a : SU n) :
    heat t a 1 = density t a := by rw [heat_symm hn ht,heat,inv_one,one_mul]

theorem point_source (hn : 0 < n) (ht : 0 < t) (a b c d : SU n)
    (ha : density t a = density t b) (hc : density t c = density t d)
    (h : ∀ k, weighted hn k t a + weighted hn k t b ≤ weighted hn k t c + weighted hn k t d) :
    density t a ≤ density t c := by
  by_contra! hh
  let g := fun x => heat t a x + heat t b x - (heat t c x + heat t d x)
  have cont (a : SU n) : Continuous (heat t a) :=
    (density_cont hn ht).comp (continuous_const.mul continuous_id)
  have hg : Continuous g := ((cont a).add (cont b)).sub ((cont c).add (cont d))
  have hp : 0 < g 1 := by
    simp only [g,heat_at_one hn ht]
    linarith
  have hz : 0 < bump (1:SU n) := by rw [bump_one]; positivity
  obtain ⟨k,hk⟩ := detect hn hg bump_cont bump_nonneg hz bump_top hp
  unfold g at hk
  rw [subtract_integrals hn ht] at hk
  exact (h k).not_gt (sub_pos.mp hk)

end
end HeatKernel.FirstFoot.SmallRanks
