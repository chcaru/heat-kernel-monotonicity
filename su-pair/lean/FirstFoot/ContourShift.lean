/-
The endpoints of the line integral can move along their regular boundary components.
-/
import FirstFoot.ContourGraph
import FirstFoot.PairedTails

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

namespace Graph

variable {J F : ℂ → ℂ} {x : ℝ → ℝ} (G : Graph J F x)
include G

theorem move {a c t b : ℝ} (ht : t = 0 ∨ t = π)
    (hs : t = π → b ∉ [[a,c]]) :
    (primitive (tested F b) (pt a t)).im = (primitive (tested F b) (pt c t)).im := by
  have ht' : t ∈ Icc 0 π := by rcases ht with h|h <;> simp [h,pi_pos.le]
  apply slide (F := tested F b)
  · intro y hy
    exact tested_deriv G.entire ht' fun he hey => hs he (hey ▸ hy)
  intro y _
  have hp : (pt y t).im = 0 ∨ (pt y t).im = π := by rw [im]; exact ht
  simp [tested,Complex.mul_im,G.real _ hp,phi_real hp]

theorem vertical {c b : ℝ} (hc : b ∉ [[x π,c]]) :
    value F x b π - value F x b 0 =
      (∫ y in Ioo 0 π, (tested F b (pt c y)).re)/π := by
  have h0 : c ≠ b := fun he => hc (he ▸ right_mem_uIcc)
  have hd (y : ℝ) (hy : y ∈ Icc 0 π) :=
    tested_deriv G.entire (x := c) (b := b) hy (fun _ => h0)
  rw [value,value,← sub_div,G.move (Or.inr rfl) (fun _ => hc),
      G.move (c := c) (Or.inl rfl) (fun he => (pi_pos.ne he).elim),rise hd]
  have hball (y : ℝ) (hy : y ∈ Icc 0 π) :
      pt c y ∈ Metric.ball (c:ℂ) (√((b-c)^2+π^2)) := by
    have := safe hy (fun _ => h0)
    simpa [Metric.mem_ball,dist_eq_norm,pt] using this
  refine Complex.continuous_re.comp_continuousOn
    ((tested_diff G.entire b c).continuousOn.comp ?_ hball)
  unfold pt
  fun_prop

theorem segment {X : ℤ → ℝ} {c : ℝ} (hx : StrictMono X)
    (ht : Inside X (x π)) (hi : Inside X c) (i : ℤ) :
    IntegrableOn (fun t => density F x t * Circle.k (cos t) (X i-x t)) (Ioo 0 π) ∧
    (∫ t in Ioo 0 π, density F x t * Circle.k (cos t) (X i-x t)) =
      (∫ t in Ioo 0 π, (tested F (X i) (pt c t)).re)/π := by
  have hr : X i ∉ [[x π,c]] := by
    intro he
    have ha := ht.1
    have hb := ht.2
    have hc := hi.1
    have hd := hi.2
    rcases le_or_gt i 0 with h|h
    · have h' := hx.monotone h
      rcases mem_uIcc.mp he with h|h <;> linarith [h.1,h.2]
    have h' := hx.monotone (show 1 ≤ i by omega)
    rcases mem_uIcc.mp he with h|h <;> linarith [h.1,h.2]
  have hu : x π ≠ X i := fun he => hr (he ▸ left_mem_uIcc)
  rw [← G.vertical hr]
  exact G.value_integral hu

end Graph

end Contour

end
end HeatKernel.FirstFoot
