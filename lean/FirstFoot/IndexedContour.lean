/-
From the adjacent minor and local coefficient data to every vacancy derivative and the strict mean.
-/
import FirstFoot.IndexedMinor
import FirstFoot.SampleMotion
import FirstFoot.RayData
import FirstFoot.ContourImplicit

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open MeasureTheory
variable {n p m r : ℕ} (M : Motion n (p+1)) (Y : Trajectory m) (Z : Trajectory r)
    {T : ℝ} (ht : 0 < T)
    (hf : Folded m (Y.X T) 1)
    (hc : ∀ i, pairCenter (Y.X T) (-1) i < M.first T)
    (hz : Adjacent M.turn.val M.chart Z)
    {g : ℤ → ℝ}
    (hg : Field signedBose (M.chart.X T) (correction g))
    (hd : ∀ i, M.chart.v T i/2 = g i + M.turn.val - (M.tilts Y ht i).mean)
include hf hc hz hg hd

theorem indexed_contour {b : ℝ} (A : Laurent.Deformation (M.P ht))
    (hb : 0 < b) (hw : M.AdjacentMinor Y Z ht A.B b) (hn : m+r = 2*n) :
    ∃ q : IntegerLaw, (∀ j, HasDerivAt (M.steinAt Y ht A j) (-q.cdf j) 0) ∧
      q.Full ∧ q.mean < 1 := by
  obtain ⟨U,hgap,hs⟩ := Sampling.interlacing M Y Z ht hn A hb hw
  rw [M.chart_X] at hgap
  have hphase := hs.indexed_data M ht hgap
  obtain ⟨x,hcont,htop,hx,hl,hu⟩ := hphase.graph_at (RayCount.left_end M ht)
  rw [← M.chart_X] at hx htop
  have H : ∀ t ∈ Set.Ioo 0 Real.pi, DifferentiableAt ℝ x t := by
    intro t hs
    have he := isOpen_Ioo.mem_nhds hs
    exact (Contour.implicit_deriv (Contour.gradient A (M.first T))
      (hcont.continuousAt (Filter.mem_of_superset he Set.Ioo_subset_Icc_self))
      (Filter.eventually_of_mem he hl) (hu t hs).ne').differentiableAt
  have G := Contour.graph A (M.first T) hcont H hl hu
  have hwts := G.weights (M.chart_row T ht).toOrderedLift (M.inside ht)
    A.summable.1 A.zero (Contour.central _ _) htop
  have he := M.minor Y Z ht hb A.zero A.summable.1 A.summable.2 hw
  obtain ⟨q,hq,hfull,hmean⟩ := M.indexed_minor Y Z ht hf hc hz hg hd he
    ((Contour.interior _ _).mono fun t h => ⟨(hx t h).1.le,(hx t h).2.le⟩) hwts
  exact ⟨q,fun j => by rw [hq]; exact hw.derivative j,hfull,hmean⟩

end Motion

end
end HeatKernel.FirstFoot
