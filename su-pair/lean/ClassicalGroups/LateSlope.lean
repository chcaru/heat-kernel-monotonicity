/-
The rescaled large-time limit of the edge derivative in the u coordinate.
-/
import ClassicalGroups.LateCoordinate

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians (Vec)
open Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

theorem limit (hn : 3 ≤ n) (h : Pair u v) :
    Tendsto (fun t => exp (t*first n)*deriv (traceLine t u v) 0) atTop (𝓝 (2*n*rise u v)) := by
  obtain ⟨r,hr,hh⟩ := uniform_trace hn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),hr.eventually (gt_mem_nhds hε)] with t ht he
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hh t ht u v h) he

theorem edge_limit (hn : 3 ≤ n) :
    Tendsto (fun t => exp (t*first (n+1))*deriv (Layer.edgeF n (π^2/t)) (1/n))
      atTop (𝓝 (-4*π*↑(n+1:ℕ)*n*sin (2*π/n))) := by
  have hp : 0 < n := by omega
  have h := (limit (by omega : 3 ≤ n+1) (foot_pair hp)).mul_const (↑(n+1:ℕ):ℝ)
  have he : 2*↑(n+1:ℕ)*rise (atFoot n) (b n)*↑(n+1:ℕ) =
      -4*π*↑(n+1:ℕ)*n*sin (2*π/n) := by
    rw [mul_assoc,foot_rise hp]
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [foot_edge n ht,deriv_comp_add_const,zero_add,Layer.F_deriv hp (by positivity)]
  ring
end
end HeatKernel.FirstFoot.Spectral
