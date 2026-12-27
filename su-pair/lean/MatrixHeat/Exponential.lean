/-
A bound for the moment generating function at every time and
for every ambient matrix. This uses integration by parts at positive
times and weak convergence at the initial point.
-/
import MatrixHeat.Expectation

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem exponential_bound {f g : ℝ → ℝ} {a : ℝ}
    (hd : ∀ s, 0 < s → HasDerivAt f (g s) s)
    (hm : ∀ s, 0 < s → g s ≤ a*f s) (hi : Tendsto f (𝓝[>] 0) (𝓝 1))
    (ht : 0 < t) : f t ≤ exp (a*t) := by
  let F := fun s => f s * exp (-a*s)
  have he (s) (hs : 0 < s) : HasDerivAt F ((g s-a*f s)*exp (-a*s)) s := by
    refine ((hd s hs).fun_mul (((hasDerivAt_id' s).const_mul (-a)).exp)).congr_deriv ?_
    ring
  have hdiff : DifferentiableOn ℝ F (Set.Ioi 0) :=
    fun s hs => (he s hs).differentiableAt.differentiableWithinAt
  have ha : AntitoneOn F (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hdiff.continuousOn (hdiff.mono interior_subset)
    intro s hs
    have hs' : 0 < s := interior_subset hs
    rw [(he s hs').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm s hs')) (exp_pos _).le
  have hc : Continuous (fun s : ℝ => exp (-a*s)) := by fun_prop
  have hl : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have h := hi.mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    simpa only [mul_zero,exp_zero,one_mul] using h
  have hu : F t ≤ 1 := by
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact ha hs.1 ht hs.2.le
  rw [show F t = f t / exp (a*t) by simp only [F,neg_mul,exp_neg,div_eq_mul_inv],
    div_le_iff₀ (exp_pos _),one_mul] at hu
  exact hu

theorem tilt_average (hn : 0 < n) (A : Mat n) (ht : 0 < t) :
    average hn (tiltTest A) t ≤ exp (growth A * t) := by
  let b : Fin n := ⟨0,hn⟩
  apply exponential_bound (fun _ h => average_deriv hn b (tilt_regular A) h)
    (fun _ h => average_le hn b A h) _ ht
  have he := (fundamental hn (canonical_frame b)).source _ (tilt_regular A).cont
  rw [tilt_one] at he
  exact he

end
end HeatKernel.FirstFoot.MatrixHeat
