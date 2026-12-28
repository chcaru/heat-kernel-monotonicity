/-
All degrees. No external certificate, numerical estimate or asymptotic hypothesis.
-/
import ClassicalGroups.FewLate
import ClassicalGroups.NineChecks

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

open scoped Matrix.Norms.L2Operator
open Turns Transitions Weyl Branches
/-- The first nonidentity center in every degree at least five.
The unique time here is the one in EdgeJets.central_transition,
since the latter is a critical time. -/
theorem first_center (hn : 5 ≤ m+1) :
    ∃ τ : ℝ,
      0 < τ ∧ τ < 3*π^2/↑(m+1:ℕ)^2 ∧
      (∀ t : ℝ, 0 < t → t ≠ τ → density t (EdgeJets.center m) < density τ (EdgeJets.center m)) ∧
      (∀ t : ℝ, 0 < t → (deriv (fun s => density s (EdgeJets.center m)) t = 0 ↔ t = τ)) ∧
      deriv (fun t => density t (EdgeJets.center m)) τ = 0 ∧
      deriv (deriv (fun t => density t (EdgeJets.center m))) τ < 0 ∧
      (∀ X Y : Mat (m+1), Geometric.Tangent X → Geometric.Tangent Y →
        second (space (Nat.succ_pos m) τ (EdgeJets.center m)) 0 X Y = 0) ∧
      (∀ t : ℝ, 0 < t → t < τ → 0 < deriv (fun s => density s (EdgeJets.center m)) t ∧
        ∀ᶠ y in 𝓝[≠] (EdgeJets.center m), density t (EdgeJets.center m) < density t y) ∧
      (∀ t : ℝ, τ < t → deriv (fun s => density s (EdgeJets.center m)) t < 0 ∧
        ∀ᶠ y in 𝓝[≠] (EdgeJets.center m), density t y < density t (EdgeJets.center m)) ∧
      iteratedDeriv 3 (fun D => density τ (EdgeJets.pointAt m D)) 0 < 0 ∧
      0 < iteratedDeriv 4 (fun D => density τ (EdgeJets.pointAt m D)) 0 ∧
      (∀ U ∈ 𝓝 (EdgeJets.center m), ∃ a ∈ U, ∃ b ∈ U,
        density τ a < density τ (EdgeJets.center m) ∧ density τ (EdgeJets.center m) < density τ b) ∧
      (∀ᶠ g in 𝓝 (EdgeJets.center m), Critical τ g ↔ g = EdgeJets.center m) ∧
      Classification (0 : Fin (m+1)) τ := by
  rcases le_or_gt 14 (m+1) with hh|hh
  · obtain ⟨τ,hτ,hb,_,hr⟩ := EarlyPeak.all_times hh
    exact ⟨τ,hτ,hb,hr⟩
  exact from_small hn (all_small hn (by omega))
    (fun _ ht => LateTime.Finite.few_late hn (by omega) 0 ht)
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
