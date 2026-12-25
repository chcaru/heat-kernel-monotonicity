/-
An interior counterexample in exactly n traceless coordinates.
-/
import FirstFoot.LatUnique

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

open Radial

variable {d : ℕ} {t y : ℝ}

def Segment (t : ℝ) {n : ℕ} (w : Vec n) : Prop :=
  minimal w ∧ (∀ s ∈ Set.Ico (0:ℝ) 1, unique (s • w)) ∧
    ∀ b : ℝ, b < 1 → ∃ u v : ℝ, b < u ∧ 0 < u ∧ u < v ∧ v < 1 ∧
      0 < wrap t (u • w) ∧ wrap t (u • w) < wrap t (v • w)

theorem segment {ht : 0 < t} (h : Good d ht y) :
    Segment t (lift d y) := by
  have hm : minimal (lift d y) := by
    simpa using h.2.2.2.1 1 (Set.right_mem_Icc.mpr zero_le_one)
  exact ⟨hm,fun _ hs => unique_inside hm hs.1 hs.2,fun _ hb => interior h hb⟩

theorem segment_neg {n : ℕ} {w : Vec n} (h : Segment t w) :
    Segment t (-w) := by
  have hm := minimal_neg h.1
  refine ⟨hm,fun _ hs => unique_inside hm hs.1 hs.2,fun b hb => ?_⟩
  obtain ⟨u,v,h1,h2,h3,h4,h5,h6⟩ := h.2.2 b hb
  exact ⟨u,v,h1,h2,h3,h4,by simpa only [smul_neg,inversion] using And.intro h5 h6⟩

end Lattice

end
end HeatKernel.FirstFoot
