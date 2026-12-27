/-
Compare two interior points by increasing the first coordinate and
then the second. Pass to the outer endpoint by continuity.
-/
import SmallRanks.Angular

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {full : Bool} {U E : Scalar} {t x y a b : ℝ}

theorem line_le {f : ℝ → ℝ} (hle : a ≤ b)
    (hf : Differentiable ℝ f) (hd : ∀ s ∈ Set.Ioo a b, deriv f s ≤ 0) :
    f b ≤ f a := by
  have hh := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    hf.continuous.continuousOn hf.differentiableOn (by rwa [interior_Icc])
  exact hh ⟨le_rfl,hle⟩ ⟨hle,le_rfl⟩ hle

theorem cell.scale (hc : cell full x y) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    cell full (s*x) (s*y) :=
  ⟨mul_nonneg hs.1 hc.1,by linarith [mul_le_mul_of_nonneg_left hc.2.1 hs.1],
    (mul_le_mul_of_nonneg_left hc.2.2.1 hs.1).trans (mul_le_of_le_one_left pi_pos.le hs.2),
    fun h => by rw [hc.2.2.2 h,mul_zero]⟩

theorem Evolution.rectangle (hu : Evolution full E U) (he : Gauge full E)
    (ht : 0 < t) (hl : cell full a b) (hr : cell full x y)
    (hax : a ≤ x) (hby : b ≤ y) (hx : x < π) : U t x y ≤ U t a b := by
  apply le_trans (b := U t x b)
  · apply line_le hby (hu.second t x)
    intro r h
    have hp := hl.1.trans_lt h.1
    have hv : cell full x r := ⟨hp.le,by linarith [hr.2.1,h.2],hx.le,
      fun e => by linarith [hr.2.2.2 e,h.2]⟩
    have hi := hv.core (by linarith [hr.2.1,h.2]) hx.ne
    exact (hu.angular he ht hv hi).2
  apply line_le hax (fun r => hu.first t r b)
  intro r h
  have hv : cell full r b :=
    ⟨hl.1,hl.2.1.trans h.1.le,h.2.le.trans hx.le,hl.2.2.2⟩
  have hi := hv.core (hl.2.1.trans_lt h.1).ne (h.2.trans hx).ne
  exact (hu.angular he ht hv hi).1

theorem Evolution.along (hu : Evolution full E U) (he : Gauge full E)
    (ht : 0 < t) (hc : cell full x y) :
    AntitoneOn (fun s => U t (s*x) (s*y)) (Set.Icc (0:ℝ) 1) := by
  intro r hr s hs hrs
  rcases hrs.eq_or_lt with h|h
  · rw [h]
  have hf : Continuous (fun w : ℝ => U t (w*x) (w*y)) :=
    hu.cont.comp (by fun_prop : Continuous (fun w : ℝ => (t,w*x,w*y)))
  apply le_of_tendsto (hf.continuousWithinAt (x := s) (s := Set.Iio s))
  filter_upwards [Ioo_mem_nhdsLT h] with w hw
  have hx : 0 ≤ x := by linarith [hc.1,hc.2.1]
  have hp := hr.1.trans hw.1.le
  exact hu.rectangle he ht (hc.scale hr) (hc.scale ⟨hp,hw.2.le.trans hs.2⟩)
    (mul_le_mul_of_nonneg_right hw.1.le hx) (mul_le_mul_of_nonneg_right hw.1.le hc.1)
    ((mul_le_mul_of_nonneg_left hc.2.2.1 hp).trans_lt
      (mul_lt_of_lt_one_left pi_pos (hw.2.trans_le hs.2)))

end
end HeatKernel.FirstFoot.SmallRanks
