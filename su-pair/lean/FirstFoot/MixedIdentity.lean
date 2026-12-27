/-
The inverse-time derivative of the unnormalized score in terms of the first moment.
-/
import FirstFoot.MixedTransport

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t : ℝ} {L : IntegerLaw}

theorem rapid_summable {p : Coeff} (hp : Rapid p) : Summable p :=
  (hp 0).congr fun k => by simp [stretch]

theorem at_turn {y : ℝ} (hm : 2 ≤ m) (ht : 0 < t)
    (hy : 0 < y) (hu : y < 1) (hl : LawAt m ht y L) :
    HasDerivAt (score m y) (2*(L.mean-1-y)) t := by
  have hm' : 0 < m := by omega
  obtain ⟨Y,h⟩ := common_exists hm'
  obtain ⟨c,hc⟩ := exists_between ((Y.row _ ht).strict (by decide : (0:ℤ) < 1))
  have hi : Inside (Y.X t) c := hc
  have hn := f_ne hm' ht hy hu c
  have hq (x : ℝ) := (h.radial_eq ht x).1.ne'
  have he := combine_ct hm' ht hn hq (h.expand_U ht hi) (h.expand_V ht hm' hi)
  have hb := rapid_B m ht c y
  have hz := B_zero m ht c y
  have hv := transport_test (cost (Y.row _ ht) hi (h.weighted ht hm' c))
    (twist_sum (rapid_summable hb)) (by simp only [twist,hz,mul_zero]) (reference Y t)
  have hs (i : ℤ) : slopeAt Y t y i + y =
      Jets.drift (Y.X t) i - 1 + Y.v t i/2 := sub_add_cancel _ _
  have hk := cancellation (by omega) (Y.row _ ht) ht hi (rapid_summable (rapid_P _ ht c _))
    (rapid_summable hb) (rapid_summable (rapid_D hb)) (P_zero ht hn) hz
    (h.pin_at ht hm hy hu hl c) hs hv
  apply (score_deriv hm' ht hy hu c).congr_deriv
  linarith only [he,hk]

theorem at_foot (hm : 2 ≤ m) (ht : 0 < t) (hl : FirstLaw m ht L) :
    HasDerivAt (score m (foot (m+1))) (2*(L.mean-1-foot (m+1))) t :=
  at_turn hm ht (foot_open hm).1 (foot_open hm).2 hl

end Mixed

end
end HeatKernel.FirstFoot
