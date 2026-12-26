/-
The time derivative of the uncorrected logarithmic score at any positive winding index.
-/
import FirstFoot.IndexedTrace
import FirstFoot.MixedIdentity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t : ℝ} {L : IntegerLaw}

theorem score_from (p : ℕ) {y : ℝ} (hm : 2 ≤ m) (ht : 0 < t)
    (hy : 0 < y) (hu : y < 1) (hl : LawFrom m p ht y L) :
    HasDerivAt (score m (y+p)) (2*(L.mean-1-(y+p))) t := by
  have hm' : 0 < m := by omega
  obtain ⟨Y,h⟩ := common_exists hm'
  obtain ⟨c,hc⟩ := exists_between ((Y.row _ ht).strict (by decide : (0:ℤ) < 1))
  have hi : Inside (Y.X t) c := hc
  have hn := translated_ne p hm' ht hy hu c
  have hq (x : ℝ) := (h.radial_eq ht x).1.ne'
  have he := combine_ct hm' ht hn hq (h.expand_U ht hi) (h.expand_V ht hm' hi)
  have hb := rapid_B m ht c (y+p)
  have hz := B_zero m ht c (y+p)
  have hv := transport_test (cost (Y.row _ ht) hi (h.weighted ht hm' c))
    (twist_sum (rapid_summable hb)) (by simp only [twist,hz,mul_zero]) (reference Y t)
  have hs (i : ℤ) : slopeAt Y t (y+p) i + (y+p) =
      Jets.drift (Y.X t) i - 1 + Y.v t i/2 := sub_add_cancel _ _
  have hk := cancellation hm (Y.row _ ht) ht hi (rapid_summable (rapid_P _ ht c _))
    (rapid_summable hb) (rapid_summable (rapid_D hb)) (P_zero ht hn) hz
    (h.pin_from p ht hm hy hu hl c) hs hv
  apply (translated_deriv p hm' ht hy hu c).congr_deriv
  linarith only [he,hk]

end Mixed

end
end HeatKernel.FirstFoot
