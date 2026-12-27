/-
At two interior radii the full series converges absolutely and the wrapped value increases.
-/
import FirstFoot.LatValue

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

open Radial

variable {d : ℕ} {t y : ℝ}

theorem expansion_zero (ht : 0 < t) (s y : ℝ) (d : ℕ) :
    HasSum (fun v : Fiber (d+2) 0 =>
      (Matrix.of fun i j => iteratedDeriv (pattern d j)
        (fun z => z^(consecutive (d+2) i)*exp (-t*z^2))
        (v.val j+s*lift d y j)).det)
      (level (pattern d) t (s • lift d y) 0) := by
  apply (level_sum (pattern_complete d y s) ht 0).congr_fun
  intro v
  simp only [entry_eq,lifted,Pi.smul_apply,smul_eq_mul]

theorem strict {ht : 0 < t} (h : Good d ht y) {b : ℝ} (hb : b < 1) :
    ∃ u v : ℝ, b < u ∧ 0 < u ∧ u < v ∧ v < 1 ∧
      delta (u • lift d y) ≠ 0 ∧ delta (v • lift d y) ≠ 0 ∧
      0 < kernel d t (u • lift d y) ∧
      kernel d t (u • lift d y) < kernel d t (v • lift d y) := by
  obtain ⟨hy,_,hu,_,_,_,hi⟩ := h
  obtain ⟨u,v,hb',h0,huv,hv,_,_,⟨a,ha,_⟩,⟨c,hc,_⟩,he⟩ := hi _ hb
  refine ⟨u,v,hb',h0,huv,hv,regular hy hu h0 (huv.trans hv),
    regular hy hu (h0.trans huv) hv,?_⟩
  rw [value ht ha,value ht hc]
  exact he a c ha hc

end Lattice

end
end HeatKernel.FirstFoot
