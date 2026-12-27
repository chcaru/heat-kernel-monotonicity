/-
An unrestricted graph theorem. The two barriers use only the unmarked reflection centers.
-/
import FirstFoot.FreeSides

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

open Set

variable {n : ℕ} {T c l r : ℝ} {X U P : ℤ → ℝ} {A : Deformation P}

theorem Splits.free_graph (h : Splits U c (field c A.B)) (hg : Gaps X U)
    (hr : OrderedLift n T X) (ht : 0 < T)
    (hl : ∀ i, l ≤ pairCenter X 0 i) (hu : ∀ i, pairCenter X 2 i ≤ r) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 π) ∧ Inside X (x π) ∧
      (∀ t ∈ Heights, l < x t ∧ x t < r) ∧
      (∀ t ∈ Heights, (potential c A.B (pt (x t) t)).im = 0) ∧
      (∀ t ∈ Heights, 0 < (field c A.B (pt (x t) t)).im) := by
  have H := h.ordered_lift hg hr ht
  have ha := h.anchor hg.strict
  obtain ⟨w,_,hw⟩ := ha.lower (U 1-1) (by linarith)
  obtain ⟨v,_,hv⟩ := ha.upper (U 1+1) (by linarith)
  have hb : Band (potential c A.B) (field c A.B) (lift U h.d) :=
    ⟨gradient A c,fun _ => (boundary A c _ (Or.inr (im _ _))).2,
      H.rays.1,H.rays.2,⟨w,hw⟩,⟨v,hv⟩⟩
  have hi : Inside X (U 1) := by simpa only [Inside,sub_self] using hg 1
  have h0 := hl 0
  have h1 := hu 1
  rw [pairCenter,sub_zero] at h0
  rw [pairCenter,show (2:ℤ)-1 = 1 by decide] at h1
  have hv' : U 1 ∈ Ioo l r := ⟨by linarith only [h0,hi.1],by linarith only [h1,hi.2]⟩
  obtain ⟨x,hc,_,hx,hg',hq⟩ := hb.graph
    (fun _ => (boundary A c _ (Or.inl (im _ _))).2) h.bottom ha hv'
    (hb.sides (hg.free_left h.tails hl h.d) (hg.free_right h.tails hu h.d))
  exact ⟨x,hc,hx.symm ▸ hi,hg',fun t ht => (hq _ ht).real,
    fun t ht => hb.up ht (hq _ ht).lower (hq _ ht).upper⟩

end RayCount

end
end HeatKernel.FirstFoot
