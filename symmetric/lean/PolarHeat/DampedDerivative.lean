/-
Full differential of a time power times a Gaussian at positive time.
-/
import PolarHeat.DampedPower
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Real

namespace Damp

variable {H : E → ℝ} {a : ℝ} {q : ℝ × E}

def gradient (H : E → ℝ) (a : ℝ) (q : ℝ × E) : (ℝ × E) →L[ℝ] ℝ :=
  (a * value H (a-1) q + H q.2 * value H (a-2) q) • ContinuousLinearMap.fst ℝ ℝ E -
    value H (a-1) q • ((fderiv ℝ H q.2).comp (ContinuousLinearMap.snd ℝ ℝ E))

set_option maxHeartbeats 550000 in
lemma positive_derivative (hd : DifferentiableAt ℝ H q.2) (ht : 0 < q.1) (a : ℝ) :
    HasFDerivAt (value H a) (gradient H a q) q := by
  have hs := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := q)
  have hv := hd.hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
  have hi := (hasDerivAt_inv ht.ne').comp_hasFDerivAt q hs
  have hh := (hs.rpow_const (p := a) (Or.inl ht.ne')).fun_mul (hv.neg.fun_mul hi).exp
  refine (hh.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht)] with v h
    rw [value,if_pos h,div_eq_mul_inv]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.smul_apply,smul_eq_mul,_root_.sub_apply,_root_.add_apply,
    _root_.neg_apply,ContinuousLinearMap.comp_apply,Function.comp_apply,
    gradient,value,if_pos ht]
  change q.1 ^ a * (exp (-H q.2 * q.1⁻¹) *
      (-H q.2 * (-(q.1^2)⁻¹ * v.1) + q.1⁻¹ * -(fderiv ℝ H q.2 v.2))) +
    exp (-H q.2 * q.1⁻¹) * (a * q.1 ^ (a-1) * v.1) = _
  simp only [show a-2 = a-1-1 by ring,rpow_sub_one ht.ne',
    div_eq_mul_inv (-H q.2)]
  change _ = _ * v.1 - _ * fderiv ℝ H q.2 v.2
  field_simp
  ring
end Damp
end
end PolarHeat.Geometry
