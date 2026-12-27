/-
The individual positivity theorem requires no velocity, acceleration or endpoint data.
-/
import FirstFoot.FreePositive

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {n : ℕ} {T c : ℝ} {X U P : ℤ → ℝ} {A : Deformation P}

theorem Splits.strict_weight (h : Splits U c (field c A.B)) (hg : Gaps X U)
    (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) (i : ℤ) :
    0 < weight X c A.B i := by
  have hn := hr.degree_pos ht
  have he : (labels n).Nonempty := ⟨_,mod_mem (k := 0) hn⟩
  obtain ⟨a,_,ha⟩ := exists_min_image (labels n) (pairCenter X 0) he
  obtain ⟨b,_,hb⟩ := exists_max_image (labels n) (pairCenter X 2) he
  have hl (k : ℤ) : pairCenter X 0 a ≤ pairCenter X 0 k := by
    rw [← hr.center_mod 0 k]
    exact ha _ (mod_mem hn)
  have hu (k : ℤ) : pairCenter X 2 k ≤ pairCenter X 2 b := by
    rw [← hr.center_mod 2 k]
    exact hb _ (mod_mem hn)
  obtain ⟨x,hc,hx,_,hv,hf⟩ := h.free_graph hg hr ht hl hu
  have H : ∀ t ∈ Set.Ioo 0 π, DifferentiableAt ℝ x t := by
    intro t hs
    have h0 := isOpen_Ioo.mem_nhds hs
    exact (implicit_deriv (gradient A c)
      (hc.continuousAt (Filter.mem_of_superset h0 Set.Ioo_subset_Icc_self))
      (Filter.eventually_of_mem h0 hv) (hf t hs).ne').differentiableAt
  have G := graph A c hc H hv hf
  exact G.strict_weight hr hi A.summable.1 A.zero (central _ _) hx i

end RayCount

end
end HeatKernel.FirstFoot
