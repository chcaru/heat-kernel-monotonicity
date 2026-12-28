/-
The short-time maximum is the unique global maximum for every sufficiently large degree.
-/
import ClassicalGroups.FirstComparison
import ClassicalGroups.PoleSeed
import SmallRanks.Strict
import ClassicalGroups.Peak

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


open Weyl

theorem pole_anti (hn : 2 ≤ n) :
    StrictAntiOn (fun t => density t (1:Turns.SU n)) (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : deriv (fun t => density t (1:Turns.SU n)) x < 0 := by
    let b : Fin n := ⟨0,by omega⟩
    simpa only [Winding.scalar_zero] using Triangle.pole_deriv hn b hx
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t ht => ?_)
    (fun x hx => hd x (interior_subset hx))
  exact (differentiableAt_of_deriv_ne_zero (hd t ht).ne).continuousAt.continuousWithinAt

namespace Large

variable (h : Large n) (b : Fin n)
include h b

theorem later (ht : 0 < t) (hs : t < start n) :
    profile b t < profile b ((n:ℝ)^2/2) := by
  have hp := h.plateau
  have hs' := hp.pos
  refine lt_trans ?_ (h.comparison b)
  apply log_lt_log (MatrixHeat.density_pos (Fin.pos b) (by positivity) _)
  refine lt_trans (SmallRanks.peak_strict (Fin.pos b) (by positivity)
    (Transitions.nonidentity hp.hn b).symm) ?_
  exact pole_anti hp.hn (by show 0 < π^2/start n; positivity)
    (by show 0 < π^2/t;positivity) (by gcongr)

theorem climbs (hs : start n ≤ T) (hz : score n T = 0) :
    StrictMonoOn (profile b) (Set.Icc (start n) T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht =>
    (time_jet b (h.plateau.mono ht.1)).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  have p := h.plateau.mono hx.1.le
  rw [(time_jet b p).deriv]
  exact div_pos (hz ▸ h.score_anti hx.1.le hs hx.2) p.pos

theorem falls (hs : start n ≤ T) (hz : score n T = 0) :
    StrictAntiOn (profile b) (Set.Ici T) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun t ht =>
    (time_jet b (h.plateau.mono (hs.trans ht))).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx' := hs.trans (show T < x from hx).le
  have p := h.plateau.mono hx'
  rw [(time_jet b p).deriv]
  exact div_neg_of_neg_of_pos (hz ▸ h.score_anti hs hx' hx) p.pos

theorem best (hs : start n ≤ T) (hz : score n T = 0) (ht : 0 < t) (hne : t ≠ T) :
    profile b t < profile b T := by
  rcases lt_or_ge t (start n) with hl|hl
  · refine lt_of_lt_of_le (h.later b ht hl) ?_
    have he : start n ≤ (n:ℝ)^2/2 := by unfold start;nlinarith
    rcases le_total ((n:ℝ)^2/2) T with e|e
    · exact (h.climbs b hs hz).monotoneOn ⟨he,e⟩ ⟨hs,le_rfl⟩ e
    exact (h.falls b hs hz).antitoneOn Set.self_mem_Ici e e
  rcases hne.lt_or_gt with e|e
  · exact h.climbs b hs hz ⟨hl,e.le⟩ ⟨hs,le_rfl⟩ e
  exact h.falls b hs hz Set.self_mem_Ici e.le e

end Large
end
end HeatKernel.FirstFoot.ShortTime
