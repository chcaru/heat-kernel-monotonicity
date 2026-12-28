/-
Strict time signs and the spatial type of the neighboring center over the entire positive half-line in sufficiently large degree.
-/
import ClassicalGroups.LateEnvelope
import ClassicalGroups.Expansion
import ClassicalGroups.Peak

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


open Turns Transitions Weyl

theorem decreasing :
    ∀ᶠ n : ℕ in atTop, ∀ (b : Fin n) (T : ℝ), Peak n T →
    ∀ t : ℝ, π^2/T < t → deriv (F b) t < 0 := by
  filter_upwards [LateTime.range_eventually,Moves.first_interval] with n h hf
  intro b T p t ht
  exact (le_total (n*t) (Moves.window n)).elim (hf b T p t ht) (h.decreasing b)

theorem neighboring_center :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ b : Fin n, ∃ τ : ℝ,
      0 < τ ∧ τ < 3*π^2/(n:ℝ)^2 ∧
      |τ*(n:ℝ)^2/(2*π^2) - 1 - (π^2/3 - 3)/n| ≤ C/(n:ℝ)^2 ∧
      (∀ t : ℝ, 0 < t → t ≠ τ → F b t < F b τ) ∧
      deriv (F b) τ = 0 ∧ deriv (deriv (F b)) τ < 0 ∧
      (∀ X Y : Mat n, Geometric.Tangent X → Geometric.Tangent Y →
        second (space (Fin.pos b) τ (Transitions.scalar b 1)) 0 X Y = 0) ∧
      (∀ t : ℝ, 0 < t → t < τ → 0 < deriv (F b) t ∧
        ∀ᶠ y in 𝓝[≠] (Transitions.scalar b 1), F b t < density t y) ∧
      (∀ t : ℝ, τ < t → deriv (F b) t < 0 ∧
        ∀ᶠ y in 𝓝[≠] (Transitions.scalar b 1), density t y < F b t) := by
  refine ⟨cap,by unfold cap; linarith [cap_pos],?_⟩
  filter_upwards [large,decreasing,eventually_ge_atTop 2] with n h hd hn
  intro b
  obtain ⟨T,p⟩ := h.peak
  have ht := flip_pos p.pos
  have hc := p.critical b
  refine ⟨_,ht,p.time_lt,p.expansion,fun _ ht he => p.maximum b ht he,hc.1,hc.2,?_,?_,?_⟩
  · intro X Y hx hy
    rw [central_form hn b 1 ht hx hy]
    change deriv (F b) _ / _ * _ = _
    rw [hc.1,zero_div,zero_mul]
  · intro t hp h
    have hl := p.rising b hp h
    exact ⟨hl,strict_min hn b 1 hp hl⟩
  · intro t h
    have hr := hd b T p t h
    exact ⟨hr,strict_max hn b 1 (ht.trans h) hr⟩
end
end HeatKernel.FirstFoot.ShortTime
