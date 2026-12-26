/-
Balanced Wronskian comparison at an arbitrary left reference coefficient.
-/
import FirstFoot.IndexedBilinear
import FirstFoot.ShiftProducts
import FirstFoot.WrData

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians.Data

open Jets IntegerLaw Laurent Contour RayCount Sampling

variable {m p : ℕ} (h : Data m (p+1)) {t : ℝ}

theorem shifted_minor (ht : 0 < t) (A : Deformation (h.M.P ht))
    (ha : Turn h.f t (h.turn.val+p) (h.M.first t) A) :
    ∃ b : ℝ, 0 < b ∧ h.M.AdjacentMinor (h.cooling.triple.lower.labels p)
      (h.cooling.triple.upper.labels p) ht A.B b := by
  let c := h.M.first t
  obtain ⟨u,hu,hH⟩ := h.H.labels ht c p
  obtain ⟨v,hv,hV⟩ := h.V.labels ht c p
  have hp : Rapid (h.M.P ht) :=
    rapid_smul (rapid_twist (rapid_bits (h.M.chart.row t ht) ht c)) _
  exact balanced_identity (by ring) ht ha hp (rapid_bits ((h.Y.row t ht).slide p) ht c)
    (rapid_bits ((h.Z.row t ht).slide p) ht c) hu hv hH hV

theorem shifted_law (W : Trajectory (m+1)) (hw : W.flatEnd) (ht : 0 < t)
    (A : Deformation (h.M.P ht)) (ha : Turn h.f t (h.turn.val+p) (h.M.first t) A) :
    ∃ q : IntegerLaw, (∀ j, HasDerivAt (h.M.steinAt (h.cooling.triple.lower.labels p) ht A j)
      (-q.cdf j) 0) ∧ q.Full ∧ q.mean < 1 := by
  obtain ⟨b,hb,hB⟩ := h.shifted_minor ht A ha
  let a := h.cooling.triple
  exact h.M.indexed_bilinear a.lower W a.flat hw ht a.upper a.adjacent
    (Jets.field (a.X.tail ht)) (a.speed ht) A hb hB

end Wronskians.Data

end
end HeatKernel.FirstFoot
