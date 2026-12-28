/-
Uniform majorants and exact termwise differentiation of the real heat series.
-/
import ClassicalGroups.AngularDisk

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

structure Pair (u v : Vec n) : Prop where
  start : ∑ i, u i = 0
  velocity : ∑ i, v i = 0
  point : u ∈ cube n
  bound : v ∈ cube n

def mode (hn : 0 < n) (t : ℝ) (u v : Vec n) (l : Label n) (z : ℂ) :=
  MatrixHeat.term hn l.val (t,line u v z)

def simple (t : ℝ) (u v : Vec n) (l : Label n) (s : ℝ) := (summand t (mix u v s) l.val).re
def velocity (t : ℝ) (u v : Vec n) (l : Label n) := deriv (simple t u v l) 0
def traceLine (t : ℝ) (u v : Vec n) (s : ℝ) := (Weyl.kernel t (mix u v s)).re

theorem extend_mode (hn : 0 < n) (h : Pair u v) (t : ℝ) (l : Label n) (s : ℝ) :
    mode hn t u v l s = summand t (mix u v s) l.val := by
  simp only [mode,MatrixHeat.term,MatrixHeat.damp_real,line_real,
    MatrixHeat.chi_point hn (balanced h.start h.velocity s),weight,summand]
  ring

theorem diff_mode (hn : 0 < n) (t : ℝ) (u v : Vec n) (l : Label n) :
    Differentiable ℂ (mode hn t u v l) :=
  ((MatrixHeat.term_smooth hn l.val).differentiable (by simp)).comp
    (differentiable_const _ |>.prodMk (line_diff u v))

theorem simple_deriv (hn : 0 < n) (h : Pair u v) (t : ℝ) (l : Label n) :
    HasDerivAt (simple t u v l) (deriv (mode hn t u v l) 0).re 0 := by
  have hd := (diff_mode hn t u v l ((0:ℝ):ℂ)).hasDerivAt.real_of_complex
  simpa only [extend_mode hn h,Complex.ofReal_zero] using! hd

theorem majorant (hn : 0 < n) (ht : 0 < t) :
    ∃ w : Label n → ℝ, Summable w ∧ ∀ u v : Vec n, Pair u v →
      ∀ l, ∀ z ∈ Metric.closedBall (0:ℂ) 1, ‖mode hn t u v l z‖ ≤ w l := by
  obtain ⟨B,hB⟩ := line_bound n
  refine ⟨bound t B,bound_sum _ ht B,fun u v h l z hz =>
    MatrixHeat.term_bound hn l.val (t,line u v z) ht le_rfl le_rfl
      (hB u h.point v h.bound z hz)⟩

theorem major_velocity (hn : 0 < n) (ht : 0 < t) :
    ∃ w : Label n → ℝ, Summable w ∧ ∀ u v : Vec n, Pair u v →
      ∀ l, |velocity t u v l| ≤ w l := by
  obtain ⟨w,h₁,h₂⟩ := majorant hn ht
  refine ⟨w,h₁,fun u v h l => ?_⟩
  rw [velocity,(simple_deriv hn h t l).deriv]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    (f := mode hn t u v l) (c := 0) (diff_mode _ _ _ _ _).diffContOnCl
    (fun z hz => h₂ _ _ h l z (Metric.sphere_subset_closedBall hz))


theorem velocity_sum (hn : 0 < n) (h : Pair u v) (ht : 0 < t) :
    HasSum (velocity t u v) (n.factorial*deriv (traceLine t u v) 0) := by
  obtain ⟨w,hw,hm⟩ := majorant hn ht
  have hi : MatrixHeat.LocalSeries (mode hn t u v) 0 :=
    ⟨diff_mode _ _ _ _,1,zero_lt_one,w,hw,fun l z hz => hm _ _ h l z (Metric.ball_subset_closedBall hz)⟩
  obtain ⟨hs,hd⟩ := hi.diff.2.self_of_nhds
  have ht' : ∀ s : ℝ, ∑' l, mode hn t u v l s = (n.factorial:ℂ)*Weyl.kernel t (mix u v s) :=
    fun s => by simp only [extend_mode hn h,(full_sum ht _).tsum_eq]
  have he : HasDerivAt (fun s => (n.factorial:ℝ)*traceLine t u v s)
      (deriv (fun z => ∑' l, mode hn t u v l z) 0).re 0 := by
    rw [← hs.tsum_eq]
    have he' : HasDerivAt (fun z => ∑' l, mode hn t u v l z)
        (∑' l, deriv (mode hn t u v l) 0) ((0:ℝ):ℂ) := by simpa
    simpa [ht',Complex.mul_re,traceLine] using he'.real_of_complex
  have hc : DifferentiableAt ℝ (traceLine t u v) 0 := by
    have hq := he.differentiableAt.div_const (n.factorial:ℝ)
    have h0 : (n.factorial:ℝ) ≠ 0 := by positivity
    simpa only [mul_div_cancel_left₀ _ h0] using hq
  have heq := he.deriv
  rw [deriv_const_mul _ hc] at heq
  rw [heq]
  exact (Complex.hasSum_re hs).congr_fun fun l => (simple_deriv hn h t l).deriv
end
end HeatKernel.FirstFoot.Spectral
