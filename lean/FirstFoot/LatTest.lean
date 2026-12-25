/-
The comparison for the complete eigenvalue formula at two ordinary radii.
-/
import FirstFoot.LatOnRay

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

open Radial

variable {d : ℕ} {t y : ℝ}

theorem interior {ht : 0 < t} (h : Good d ht y) {b : ℝ} (hb : b < 1) :
    ∃ u v : ℝ, b < u ∧ 0 < u ∧ u < v ∧ v < 1 ∧
      0 < wrap t (u • lift d y) ∧
      wrap t (u • lift d y) < wrap t (v • lift d y) := by
  obtain ⟨u,v,h1,h2,h3,h4,_,_,h5,h6⟩ := strict h hb
  have hp := inv_pos.mpr (constant_pos (d+1))
  refine ⟨u,v,h1,h2,h3,h4,?_⟩
  rw [on_ray d t h.1 h.2.2.1 h2 (h3.trans h4),on_ray d t h.1 h.2.2.1 (h2.trans h3) h4]
  exact ⟨mul_pos hp h5,mul_lt_mul_of_pos_left h6 hp⟩


end Lattice

end
end HeatKernel.FirstFoot
