/-
A complete checked cover of the intermediate range, conditional here only on the lattice estimates proved separately.
-/
import ClassicalGroups.GridFirst
import ClassicalGroups.GridLast

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem middle_grid : Covers 5.55 13.5 := by
  have h : Covers (RatPoint.fixed 5550000).value (RatPoint.fixed 13500000).value := Covers.join gridFirst gridLast
  rw [fixed_eq,fixed_eq] at h
  norm_num at h ⊢
  exact @h
end
end HeatKernel.FirstFoot.Ensemble
