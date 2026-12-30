/-
Differentiate the zero extension, using one spare power or a strictly positive phase.
-/
import PolarHeat.DampedDerivative

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Real

namespace Damp

variable {H : E → ℝ} {a : ℝ} {q : ℝ × E}

lemma first (h : ContDiff ℝ ∞ H) (hp : ∀ y, 0 ≤ H y) (ha : 1 < a ∨ 0 < H q.2) :
    HasFDerivAt (value H a) (gradient H a q) q := by
  rcases lt_trichotomy 0 q.1 with ht|ht|ht
  · exact positive_derivative (h.differentiable (by simp) q.2) ht a
  · have hb := vanish (a := a-1) h.continuous hp ht.symm (ha.imp_left sub_pos.mpr)
    have he : gradient H a q = 0 := by simp only [gradient,zero ht.ge,mul_zero,add_zero,
      zero_smul,sub_zero]
    rw [he,hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hb.norm.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ < ε by simpa))] with v hv
    simp only [zero ht.ge,_root_.zero_apply,sub_zero]
    rw [split,norm_mul]
    have hf := norm_fst_le (v-q)
    simp only [Prod.fst_sub,← ht,sub_zero] at hf
    exact mul_le_mul hv.le hf (norm_nonneg _) hε.le
  have he : gradient H a q = 0 := by simp only [gradient,zero ht.le,mul_zero,add_zero,
    zero_smul,sub_zero]
  rw [he]
  apply (hasFDerivAt_const (0:ℝ) q (𝕜 := ℝ)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds ht)] with y hy
  exact zero hy.le H a

lemma continuous (h : ContDiff ℝ ∞ H) (hp : ∀ y, 0 ≤ H y) (ha : 0 < a ∨ 0 < H q.2) :
    ContinuousAt (value H a) q := by
  rcases lt_trichotomy 0 q.1 with ht|ht|ht
  · exact (positive_derivative (h.differentiable (by simp) q.2) ht a).continuousAt
  · rw [ContinuousAt,zero ht.ge]
    exact vanish h.continuous hp ht.symm ha
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds ht)] with y hy
  exact zero hy.le H a
end Damp
end
end PolarHeat.Geometry
