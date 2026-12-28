/-
The complete peak theorem from a finite certificate and a late-time estimate.
-/
import ClassicalGroups.CheckedBranches

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

open scoped Matrix.Norms.L2Operator
open Turns Transitions Weyl Branches
theorem from_small (hn : 5 ≤ m+1) (hc : Certified m)
    (hd : ∀ t : ℝ, π^2 ≤ ↑(m+1:ℕ)*t → deriv (F (0:Fin (m+1))) t < 0) :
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
  obtain ⟨T,h⟩ := root hc
  have ht := flip_pos h.pos
  have he := h.critical
  have hj := cubic_quartic h
  have ha := local_classification h
  have hn' : 2 ≤ m+1 := by omega
  have hg (t : ℝ) (hp : π^2/T < t) : deriv (F (0:Fin (m+1))) t < 0 := by
    rcases lt_or_ge (↑(m+1:ℕ)*t : ℝ) (π^2) with hv|hv
    · exact h.after_peak hp ((lt_div_iff₀ (ht.trans hp)).mpr hv)
    exact hd t hv
  refine ⟨_,ht,h.time_bound,fun _ hp ne => EarlyPeak.strict_peak hn' 0 ht
    (fun _ a b => h.early a b) hg hp ne,?_,he.1,he.2,?_,?_,?_,hj.1,hj.2,
    saddle_at h hj.1,isolated_group ha,ha⟩
  · intro t hp
    refine ⟨fun hz => ?_,by rintro rfl;exact he.1⟩
    rcases lt_trichotomy t (π^2/T) with h'|h'|h'
    · exact ((h.early hp h').ne' hz).elim
    · exact h'
    exact ((hg t h').ne hz).elim
  · intro X Y hx hy
    rw [EdgeJets.center,central_form hn' 0 1 ht hx hy]
    change deriv (F 0) _ / _ * _ = _
    rw [he.1,zero_div,zero_mul]
  · intro t hp hp'
    have hl := h.early hp hp'
    exact ⟨hl,strict_min hn' 0 1 hp hl⟩
  exact fun t hp => ⟨hg t hp,strict_max hn' 0 1 (ht.trans hp) (hg t hp)⟩
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
