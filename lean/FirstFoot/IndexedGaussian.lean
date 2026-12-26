/-
The actual derivative at every zero of the lower row, indexed relative to the selected coefficient.
-/
import FirstFoot.IndexedWeights
import FirstFoot.IndexedWronskians
import FirstFoot.GaussData

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian.Data

open Wronskians Laurent Contour Sampling

variable {m p : ℕ} (h : Data m (p+1)) {t : ℝ}

theorem indexed_inputs (ht : 0 < t) :
    ∃ A : Deformation (h.wr.M.P ht),
      Turn h.wr.f t (h.turn.val+p) (h.wr.M.first t) A ∧
      ∀ i, h.wr.M.steinAt (h.wr.cooling.triple.lower.labels p) ht A i =
        tailFrom m p ht h.turn.val (h.Y.X t (i+p)) := by
  let c := h.wr.M.first t
  obtain ⟨hn,hp⟩ := h.A.moved ht c p
  have he : ((coefficients m 1 (m+1) ht c).move p).normal h.turn.val 0 = h.wr.M.P ht := by
    rw [hp]
    change _ = Laurent.base ((h.wr.M.chart.row t ht).bits ht c)
    rw [h.wr.M.chart_eq]
    rfl
  obtain ⟨A,ha,hA⟩ := make_indexed m (m+1) p ht c _ hn he
  refine ⟨A,ha,fun i => ?_⟩
  funext u
  change stein (atRadius (h.Y.X t (i+p)-c) (A.values u)) = _
  rw [hA,moved_weights]
  rfl

theorem indexed_centered (W : Trajectory (m+1)) (hw : W.flatEnd) (ht : 0 < t) :
    ∃ q : IntegerLaw, (∀ i, HasDerivAt (tailFrom m p ht h.turn.val (h.Y.X t (i+p)))
      (-q.cdf i) 0) ∧ q.Full ∧ q.mean < 1 := by
  obtain ⟨A,ha,he⟩ := h.indexed_inputs ht
  obtain ⟨q,hq,hf,hm⟩ := h.wr.shifted_law W hw ht A ha
  exact ⟨q,fun j => by rw [← he]; exact hq j,hf,hm⟩

end Gaussian.Data

end
end HeatKernel.FirstFoot
