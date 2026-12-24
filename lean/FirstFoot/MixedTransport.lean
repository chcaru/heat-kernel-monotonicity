/-
Local Laurent series of both potentials by absolute rearrangement of the label and power sums.
-/
import FirstFoot.MixedCost

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {X w : Coeff} {Y : Jets.Path m} {t x c : ℝ}

theorem evaluate_transport (hr : OrderedLift m t X) (hi : Inside X x)
    (hw : Family (fun i => w i • tail X x i)) (c : ℝ) :
    Evaluates (x-c) (transport X w c) (∑' i, w i * (-tiltTerm X x i)) := by
  let f (i k : ℤ) := w i * twist (tail X x i) k
  have hs : Summable (Function.uncurry f) := signed_cost hw
  have he : ∑' k, ∑' i, f i k = ∑' i, w i * (-tiltTerm X x i) := by
    rw [hs.tsum_comm]
    exact tsum_congr fun i => ((tilt_sum hr hi i).mul_left (w i)).tsum_eq
  rw [← he]
  refine (hs.prod_symm.prod.hasSum).congr_fun fun k => ?_
  change atRadius (x-c) (transport X w c) k = ∑' i, f i k
  rw [atRadius,twist,stretch,transport,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [show f i k = w i * twist (stretch (x-c) (tail X c i)) k by rw [stretch_tail],
    twist,stretch]
  ring

theorem Common.expand_U (h : Common Y) (ht : 0 < t) (hi : Inside (Y.X t) c) :
    Expansion c (U m t) (logarithm (Y.X t) c) := by
  filter_upwards [isOpen_Ioo.mem_nhds (show c ∈ Set.Ioo _ _ from hi)] with x hx
  have hf : Family (fun i => (1:ℝ) • tail (Y.X t) x i) := by
    simp only [one_smul]
    exact all_sum (Y.row _ ht) ht hx
  rw [h.horizontal ht x]
  rw [show logarithm (Y.X t) c = transport (Y.X t) (fun _ => 1) c by
    funext k; simp only [transport,logarithm,one_mul]]
  simpa only [one_mul] using
    evaluate_transport (w := fun _ => 1) (Y.row t ht) hx hf c

theorem Common.expand_V (h : Common Y) (ht : 0 < t) (hm : 0 < m) (hi : Inside (Y.X t) c) :
    Expansion c (V m t) (reference Y t • point.mass + transport (Y.X t) (Y.v t) c) := by
  have he : Expansion c (current Y t) (transport (Y.X t) (Y.v t) c) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show c ∈ Set.Ioo _ _ from hi)] with x hx
    exact evaluate_transport (Y.row _ ht) hx
      (cost (Y.row _ ht) hx (h.weighted ht hm x)) c
  exact ((Expansion.const c (reference Y t)).plus he).congr
    (Eventually.of_forall (fun x => (h.vertical ht hm x).symm))

end Mixed

end
end HeatKernel.FirstFoot
