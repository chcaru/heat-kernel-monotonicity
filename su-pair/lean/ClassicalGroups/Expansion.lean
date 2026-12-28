/-
Quantified two-term asymptotics in heat time and a single theorem for the global maximum.
-/
import ClassicalGroups.PeakLocation

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


def cap := 2*(errorCap+450)+9600

theorem Peak.expansion (p : Peak n T) :
    |(π^2/T)*(n:ℝ)^2/(2*π^2) - 1 - (π^2/3 - 3)/n| ≤ cap/(n:ℝ)^2 := by
  have hn := p.plateau.npos
  have ht := p.pos
  have he : ((π^2/T)*(n:ℝ)^2/(2*π^2) - 1 - (π^2/3 - 3)/n)*(n:ℝ)^2 =
      -2*(T - ((n:ℝ)^2/2+shift*n)) + 2*offset n T^2/T := by
    rw [offset,shift]
    field_simp;ring
  have hs : 0 ≤ 2*offset n T^2/T := by positivity
  have hh : 2*offset n T^2/T ≤ 9600 := by
    rw [div_le_iff₀ ht]
    have h := pow_le_pow_left₀ (abs_nonneg _) p.spread 2
    rw [sq_abs] at h
    linarith [p.low]
  rw [le_div_iff₀ (by positivity)]
  have hf := congrArg abs he
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2)] at hf
  rw [hf,abs_le,cap]
  constructor <;> linarith [abs_le.mp p.two_terms]

/-- The time derivative has the stated signs on the indicated short-time interval.
    Global maximality is quantified over the whole positive half-line. -/
theorem main_peak :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ b : Fin n, ∃ τ : ℝ,
      0 < τ ∧ τ < 3*π^2/(n:ℝ)^2 ∧
      |τ*(n:ℝ)^2/(2*π^2) - 1 - (π^2/3 - 3)/n| ≤ C/(n:ℝ)^2 ∧
      (∀ t : ℝ, 0 < t → t ≠ τ → F b t < F b τ) ∧
      deriv (F b) τ = 0 ∧ deriv (deriv (F b)) τ < 0 ∧
      (∀ t : ℝ, 0 < t → t < τ → 0 < deriv (F b) t) ∧
      (∀ t : ℝ, τ < t → t ≤ 16*π^2/(n:ℝ)^2 → deriv (F b) t < 0) := by
  refine ⟨cap,by unfold cap; linarith [cap_pos],?_⟩
  filter_upwards [large] with n h
  intro b
  obtain ⟨T,p⟩ := h.peak
  exact ⟨_,flip_pos p.pos,p.time_lt,p.expansion,fun _ ht he => p.maximum b ht he,
    (p.critical b).1,(p.critical b).2,fun _ ht h => p.rising b ht h,fun _ ht h => p.sinking b ht h⟩
end
end HeatKernel.FirstFoot.ShortTime
