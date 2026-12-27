/-
The empty minor supplies the boundary case of the same propagation argument.
-/
import FirstFoot.ParaBound

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n m r : ℕ} {y : ℝ}

theorem empty_clear (f : Heat 0) : Clear f := by
  intro t _ x
  change (Matrix.of (f.p t x ∘ consecutive 0)).det ≠ 0
  rw [Matrix.det_isEmpty]
  exact one_ne_zero

theorem first_pair (f : Heat 1) : Jets.Bilinear 1 f.wr f.trim.wr := by
  intro t _ x
  simp [Jets.heat,Heat.wr,Heat.sheet,spaceJet,timeJet,Wronskians.step,minor,det,
    Wronskians.shift]

theorem adjacent (f : Heat (n+1)) : Jets.Bilinear 1 f.wr f.trim.wr := by
  cases n with
  | zero => exact first_pair f
  | succ n => exact f.bilinear

def Start (m r : ℕ) (y : ℝ) :=
  ∀ T : ℝ, 0 < T → ∃ s, 0 < s ∧ s ≤ T ∧ Alternates (m+r) s ((bank m (m+r) y r).eval s)

theorem extend_turn (h : Good m r y) (hn : 0 < m+r) (hs : Start m (r+1) y) :
    Good m (r+1) y := by
  intro T ht
  obtain ⟨s,hp,he,ha⟩ := hs T ht
  have hb := adjacent (bank m (m+r+1) y (r+1))
  rw [strip_turn] at hb
  exact survives (columns _ _ _ _) (columns _ _ _ _) (h.ordinary hn) hb hp he ha

theorem extend_zero (h : Clear (bank m (m+1) y 0)) (hs : Start (m+1) 0 y) :
    Good (m+1) 0 y := by
  intro T ht
  obtain ⟨s,hp,he,ha⟩ := hs T ht
  have hb := adjacent (common (m+1) (m+1))
  rw [extend_common,trim,← extend_common] at hb
  exact survives (columns _ _ _ _) (columns _ _ _ _) h hb hp he ha

end Parabolic

end
end HeatKernel.FirstFoot
