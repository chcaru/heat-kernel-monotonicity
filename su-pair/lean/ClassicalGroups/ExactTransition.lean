/-
The all-time central transition and the complete local group orbit classification in the unbounded range n ≥ 49.
-/
import ClassicalGroups.LateDecrease

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


open scoped Matrix.Norms.L2Operator
open Turns Transitions Weyl Branches

theorem above_first (hn : 49 ≤ n) (b : Fin n) (ht : π^2/(6*n) ≤ t) :
    deriv (F b) t < 0 := by
  rcases le_total (n*t) 5.55 with h|h
  · exact Bridge.expanded (by omega) b ht (.inr ⟨hn,h⟩)
  rcases le_total (n*t) (log n + 9/2) with he|he
  · exact Ensemble.through_log hn b h he
  exact LateTime.decreasing hn b he

theorem strict_peak {τ : ℝ} (hn : 2 ≤ n) (b : Fin n) (ht : 0 < τ)
    (hl : ∀ s, 0 < s → s < τ → 0 < deriv (F b) s)
    (hr : ∀ s, τ < s → deriv (F b) s < 0) {s : ℝ} (hs : 0 < s) (he : s ≠ τ) :
    F b s < F b τ := by
  have hf : ContinuousOn (F b) (Set.Ioi 0) := (time_analytic hn b).continuousOn
  rcases lt_or_gt_of_ne he with h|h
  · have hd : StrictMonoOn (F b) (Set.Ioc 0 τ) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (hf.mono fun _ hx => hx.1)
      rw [interior_Ioc]
      exact fun x hx => hl _ hx.1 hx.2
    exact hd ⟨hs,h.le⟩ ⟨ht,le_rfl⟩ h
  have hd : StrictAntiOn (F b) (Set.Ici τ) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hf.mono fun _ hx => lt_of_lt_of_le ht hx)
    rw [interior_Ici]
    exact fun x hx => hr _ hx
  exact hd Set.self_mem_Ici h.le h

theorem combine_transition (hn : 14 ≤ m+1)
    (hd : ∀ t : ℝ, π^2/(6*↑(m+1:ℕ)) ≤ t → deriv (F (0:Fin (m+1))) t < 0) :
    ∃ τ : ℝ,
      0 < τ ∧ τ < 3*π^2/↑(m+1:ℕ)^2 ∧
      τ < π^2/(6*↑(m+1:ℕ)) ∧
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
  obtain ⟨τ,hτ,hh,hb,hd0,hd2,he,hl,hr,hc,hq,hs,hi,hk⟩ := first_transition hn
  have hn' : 2 ≤ m+1 := by omega
  have hg (t : ℝ) (ht : τ < t) : deriv (F (0:Fin (m+1))) t < 0 := by
    rcases le_total t (π^2/(6*↑(m+1:ℕ))) with hu|hu
    · exact (hr t ht hu).1
    exact hd t hu
  refine ⟨τ,hτ,hh,hb,fun _ hp ne => strict_peak hn' 0 hτ (fun x h h' => (hl x h h').1) hg hp ne,
    ?_,hd0,hd2,he,hl,?_,hc,hq,hs,hi,hk⟩
  · intro t ht
    refine ⟨fun h => ?_,by rintro rfl;exact hd0⟩
    rcases lt_trichotomy t τ with h'|h'|h'
    · exact ((hl t ht h').1.ne' h).elim
    · exact h'
    exact ((hg t h').ne h).elim
  exact fun t ht => ⟨hg t ht,strict_max hn' 0 1 (hτ.trans ht) (hg t ht)⟩


/-- Full all-time classification at the first nontrivial center in every
dimension n = m+1 ≥ 49. No numerical input is assumed. -/
theorem exact_transition (hn : 49 ≤ m+1) :
    ∃ τ : ℝ,
      0 < τ ∧ τ < 3*π^2/↑(m+1:ℕ)^2 ∧
      τ < π^2/(6*↑(m+1:ℕ)) ∧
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
      Classification (0 : Fin (m+1)) τ :=
  combine_transition (by omega) fun _ ht => above_first hn 0 ht
end
end HeatKernel.FirstFoot.EarlyPeak
