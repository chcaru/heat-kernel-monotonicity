/-
First time crossing on the explicit window, including the full local orbit statement.
-/
import ClassicalGroups.FiniteBranches

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}

open scoped Matrix.Norms.L2Operator
open Turns Transitions Weyl Branches

/-- For n = m+1 ≥ 14 all conclusions about the local bifurcation at
the first critical time are unconditional. The interval of derivative
control here ends at π²/(6n). -/
theorem first_transition (hn : 14 ≤ m+1) :
    ∃ τ : ℝ,
      0 < τ ∧ τ < 3*π^2/↑(m+1:ℕ)^2 ∧
      τ < π^2/(6*↑(m+1:ℕ)) ∧
      deriv (fun t => density t (EdgeJets.center m)) τ = 0 ∧
      deriv (deriv (fun t => density t (EdgeJets.center m))) τ < 0 ∧
      (∀ X Y : Mat (m+1), Geometric.Tangent X → Geometric.Tangent Y →
        second (space (Nat.succ_pos m) τ (EdgeJets.center m)) 0 X Y = 0) ∧
      (∀ t : ℝ, 0 < t → t < τ → 0 < deriv (fun s => density s (EdgeJets.center m)) t ∧
        ∀ᶠ y in 𝓝[≠] (EdgeJets.center m), density t (EdgeJets.center m) < density t y) ∧
      (∀ t : ℝ, τ < t → t ≤ π^2/(6*↑(m+1:ℕ)) → deriv (fun s => density s (EdgeJets.center m)) t < 0 ∧
        ∀ᶠ y in 𝓝[≠] (EdgeJets.center m), density t y < density t (EdgeJets.center m)) ∧
      iteratedDeriv 3 (fun D => density τ (pointAt m D)) 0 < 0 ∧
      0 < iteratedDeriv 4 (fun D => density τ (pointAt m D)) 0 ∧
      (∀ U ∈ 𝓝 (EdgeJets.center m), ∃ a ∈ U, ∃ b ∈ U,
        density τ a < density τ (EdgeJets.center m) ∧ density τ (EdgeJets.center m) < density τ b) ∧
      (∀ᶠ g in 𝓝 (EdgeJets.center m), Critical τ g ↔ g = EdgeJets.center m) ∧
      Classification (0 : Fin (m+1)) τ := by
  obtain ⟨T,h⟩ := turn hn
  have ht := flip_pos h.pos
  have he := h.critical_time 0
  have hc := cubic_quartic h
  have ha := local_classification h
  have hn' : 2 ≤ m+1 := by omega
  refine ⟨_,ht,time_bound h,div_lt_div_of_pos_left (by positivity) (by positivity) h.strict,
    he.1,he.2,?_,?_,?_,hc.1,hc.2,saddle_at h hc.1,isolated_group ha,ha⟩
  · intro X Y hx hy
    rw [EdgeJets.center,central_form hn' 0 1 ht hx hy]
    change deriv (F 0) _ / _ * _ = _
    rw [he.1,zero_div,zero_mul]
  · intro t hp hp'
    have hl := h.early 0 hp hp'
    exact ⟨hl,strict_min hn' 0 1 hp hl⟩
  · intro t hp hu
    have hr := h.after 0 hp hu
    exact ⟨hr,strict_max hn' 0 1 (ht.trans hp) hr⟩
end
end HeatKernel.FirstFoot.EarlyPeak
