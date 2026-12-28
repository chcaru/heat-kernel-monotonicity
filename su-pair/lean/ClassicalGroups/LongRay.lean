/-
Uniform long-time derivative on all minimizing diagonal rays.
-/
import ClassicalGroups.TraceAsymptotic

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

theorem within_cube (hn : 0 < n) (hu : ∑ i, u i = 0) (hw : Width u) : u ∈ cube n := by
  obtain ⟨c,hc⟩ := hw
  have hp : 0 < (n:ℝ) := by positivity
  have hl : (n:ℝ)*(c-1/2) ≤ 0 := by
    simpa only [hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => (hc i).1)
  have hr : 0 ≤ (n:ℝ)*(c+1/2) := by
    simpa only [hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => (hc i).2)
  have h₁ := le_of_mul_le_mul_left (show (n:ℝ)*(c-1/2) ≤ n*0 by simpa using hl) hp
  have h₂ := le_of_mul_le_mul_left (show (n:ℝ)*0 ≤ n*(c+1/2) by simpa using hr) hp
  constructor
  · intro i
    change -1 ≤ u i
    linarith [(hc i).1]
  intro i
  change u i ≤ 1
  linarith [(hc i).2]

def radial (t : ℝ) (hu : ∑ i, u i = 0) :=
  deriv (fun s => density t (ray (generator u) (one_parameter hu).2.1 s)) 1

theorem ray_deriv (hn : 0 < n) (hu : ∑ i, u i = 0) (ht : 0 < t) :
    radial t hu = deriv (traceLine t u u) 0 := by
  let γ := ray (generator u) (one_parameter hu).2.1
  have he : traceLine t u u = fun s => density t (γ (s+1)) := by
    funext s
    have ha : Coordinates (γ (s+1)).val (mix u u s) := by
      refine ⟨balanced hu hu s,1,?_⟩
      change NormedSpace.exp ((s+1) • generator u)*1 = 1*point (mix u u s)
      rw [← generator_smul,exponential,one_mul,mul_one,add_smul,one_smul,add_comm _ u,mix]
    rw [traceLine,density_spec hn ht _ ha,Complex.ofReal_re]
  rw [he]
  simpa only [zero_add] using! (deriv_comp_add_const (fun x => density t (γ x)) 1 0).symm

theorem radial_asymptotic (hn : 3 ≤ n) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ t : ℝ, 1 ≤ t →
      ∀ (u : Vec n) (hu : ∑ i, u i = 0), Width u →
      |exp (t*first n)*radial t hu - 2*n*rise u u| ≤ r t := by
  obtain ⟨r,hr,h⟩ := uniform_trace hn
  refine ⟨r,hr,?_⟩
  intro t ht u hu hw
  have hi := within_cube (by omega) hu hw
  rw [ray_deriv (by omega) hu (by linarith)]
  exact h t ht u u ⟨hu,hu,hi,hi⟩
end
end HeatKernel.FirstFoot.Spectral
