/-
The strict global central transition, its jets and the complete local orbits for every degree at least 14.
-/
import ClassicalGroups.RangeA4
import ClassicalGroups.RangeB3
import ClassicalGroups.RangeC2
import ClassicalGroups.RangeD2
import ClassicalGroups.RatioFirst
import ClassicalGroups.RatioMiddle
import ClassicalGroups.RatioUpper
import ClassicalGroups.RatioLast
import ClassicalGroups.FiveTime

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}

open scoped Matrix.Norms.L2Operator
open Turns Transitions Weyl Branches

theorem from_first (hn : 14 ≤ n) (b : Fin n) (ht : π^2/(6*n) ≤ t) :
    deriv (F b) t < 0 := by
  have hp := Fin.pos b
  have h : 0 < t := lt_of_lt_of_le (by positivity) ht
  rcases le_or_gt 49 n with h49|h49
  · exact above_first h49 b ht
  rcases le_or_gt 16 n with h16|h16
  case inr =>
    rcases le_total (n*t) 4 with he|he
    · exact Narrow.negative hn (by omega) b ht he
    rcases le_total (n*t) 8 with hl|hl
    · exact Ensemble.Strip.gatesA hn (by omega) b h he hl
    exact LateTime.Finite.afterA hn (by omega) b hl
  rcases le_total (n*t) 4.4 with he|he
  · exact Bridge.expanded h16 b ht (.inl he)
  rcases le_or_gt 20 n with h20|h20
  case inr =>
    rcases le_total (n*t) 8 with hl|hl
    · exact Ensemble.Strip.gatesB h16 (by omega) b h he hl
    exact LateTime.Finite.afterA hn (by omega) b hl
  have hπ : π^2 < 9.87 := by nlinarith [pi_lt_d4,pi_pos]
  rcases le_total (n*t) 4.8 with hw|hw
  · have hh : 5.76 ≤ n*t*(6-n*t) := by nlinarith
    have hi : (20:ℝ) ≤ n := by exact_mod_cast h20
    apply Bridge.negative (by omega) b h
    linarith [mul_le_mul (show 21 ≤ (n:ℝ)+1 by linarith) hh (by norm_num) (by linarith)]
  rcases le_or_gt 32 n with h32|h32
  case inr =>
    rcases le_total (n*t) 8.5 with hl|hl
    · exact Ensemble.Strip.gatesC h20 (by omega) b h hw hl
    exact LateTime.Finite.afterB h20 (by omega) b hl
  rcases le_total (n*t) 5.3 with hy|hy
  · have hh : 3.71 ≤ n*t*(6-n*t) := by nlinarith
    have hi : (32:ℝ) ≤ n := by exact_mod_cast h32
    apply Bridge.negative (by omega) b h
    linarith [mul_le_mul (show 33 ≤ (n:ℝ)+1 by linarith) hh (by norm_num) (by linarith)]
  rcases le_total (n*t) 9 with hl|hl
  · exact Ensemble.Strip.gatesD h32 (by omega) b h hy hl
  rcases le_or_gt n 39 with hz|hz
  · exact LateTime.Finite.afterC h32 hz b hl
  exact LateTime.Finite.afterD (n:=n) (by omega) (by omega) b hl

theorem all_times (hn : 14 ≤ m+1) :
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
  combine_transition (by omega) fun _ ht => from_first hn 0 ht
end
end HeatKernel.FirstFoot.EarlyPeak
