/-
The full first-center theorem, including the saddle, for all sufficiently large degrees n = m + 1.
-/
import ClassicalGroups.CubicSaddle

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


open Turns Transitions Weyl

abbrev center (m : ℕ) := Transitions.scalar (0:Fin (m+1)) 1

/-- `pointAt m D` is the geodesic with lifted coordinates
    `(1+D) • Transitions.lift 0 1`. The indicated orders are derivatives in D.
    The quantifier over degrees is eventual and gives no assertion at a specified m. -/
theorem central_transition :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∃ τ : ℝ,
      0 < τ ∧ τ < 3*π^2/↑(m+1:ℕ)^2 ∧
      |τ*↑(m+1:ℕ)^2/(2*π^2) - 1 - (π^2/3 - 3)/↑(m+1:ℕ)| ≤ C/↑(m+1:ℕ)^2 ∧
      (∀ t : ℝ, 0 < t → t ≠ τ → density t (center m) < density τ (center m)) ∧
      deriv (fun t => density t (center m)) τ = 0 ∧
      deriv (deriv (fun t => density t (center m))) τ < 0 ∧
      (∀ X Y : Mat (m+1), Geometric.Tangent X → Geometric.Tangent Y →
        second (space (Nat.succ_pos m) τ (center m)) 0 X Y = 0) ∧
      (∀ t : ℝ, 0 < t → t < τ → 0 < deriv (fun s => density s (center m)) t ∧
        ∀ᶠ y in 𝓝[≠] (center m), density t (center m) < density t y) ∧
      (∀ t : ℝ, τ < t → deriv (fun s => density s (center m)) t < 0 ∧
        ∀ᶠ y in 𝓝[≠] (center m), density t y < density t (center m)) ∧
      iteratedDeriv 3 (fun D => density τ (pointAt m D)) 0 < 0 ∧
      0 < iteratedDeriv 4 (fun D => density τ (pointAt m D)) 0 ∧
      ∀ U ∈ 𝓝 (center m), ∃ a ∈ U, ∃ b ∈ U,
        density τ a < density τ (center m) ∧ density τ (center m) < density τ b := by
  refine ⟨cap,by unfold cap; linarith [cap_pos],?_⟩
  filter_upwards [at_peak,cubic_quartic,(tendsto_add_atTop_nat 1).eventually decreasing]
    with m p hc hd
  have ht := flip_pos p.pos
  have hn := p.plateau.hn
  have he := p.critical 0
  refine ⟨_,ht,p.time_lt,p.expansion,fun _ ht ha => p.maximum 0 ht ha,he.1,he.2,
    ?_,?_,?_,hc.1,hc.2,saddle p hc.1⟩
  · intro X Y hx hy
    rw [center,central_form hn 0 1 ht hx hy]
    change deriv (F 0) _ / _ * _ = _
    rw [he.1,zero_div,zero_mul]
  · intro t hp h
    have hl := p.rising 0 hp h
    exact ⟨hl,strict_min hn 0 1 hp hl⟩
  · intro t h
    have hr := hd 0 _ p t h
    exact ⟨hr,strict_max hn 0 1 (ht.trans h) hr⟩
end
end HeatKernel.FirstFoot.EdgeJets
