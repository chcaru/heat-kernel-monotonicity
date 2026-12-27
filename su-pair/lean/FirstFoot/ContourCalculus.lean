/-
The two Cauchy--Riemann identities and integration along a graph.
-/
import FirstFoot.ContourPlane
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

variable {x : ℝ → ℝ} {t u : ℝ} {J : ℂ → ℂ} {v : ℂ}

theorem xy {l y : ℝ → ℝ} {a b : ℝ}
    (hl : HasDerivAt l a t) (hy : HasDerivAt y b t) :
    HasDerivAt (fun w => pt (l w) (y w)) (pt a b) t :=
  hl.ofReal_comp.add (hy.ofReal_comp.mul_const Complex.I)

theorem path {q : ℝ → ℂ} {d : ℂ} (hf : HasDerivAt J v (q t)) (hq : HasDerivAt q d t) :
    HasDerivAt (fun w => (J (q w)).im) (v*d).im t := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf.comp t hq)

theorem along (hf : HasDerivAt J v (pt (x t) t)) (hx : HasDerivAt x u t) :
    HasDerivAt (fun w => (J (pt (x w) w)).im) (v.re+v.im*u) t := by
  simpa [pt,Complex.mul_im,add_comm] using path (q := fun w => pt (x w) w) (t := t) hf (xy hx (hasDerivAt_id' t))

theorem hor {a : ℝ} (hf : HasDerivAt J v (pt a t)) :
    HasDerivAt (fun w => (J (pt w t)).im) v.im a := by
  simpa [pt] using path (q := fun w => pt w t) (t := a) hf (xy (hasDerivAt_id' a) (hasDerivAt_const a t))

theorem vert {a : ℝ} (hf : HasDerivAt J v (pt a t)) :
    HasDerivAt (fun w => (J (pt a w)).im) v.re t := by
  simpa using along hf (hasDerivAt_const t a)

theorem slide {a b : ℝ} {F : ℂ → ℂ}
    (hd : ∀ y ∈ [[a,b]], HasDerivAt J (F (pt y t)) (pt y t))
    (hi : ∀ y ∈ [[a,b]], (F (pt y t)).im = 0) :
    (J (pt a t)).im = (J (pt b t)).im := by
  have hp (y : ℝ) (hy : y ∈ [[a,b]]) :
      HasDerivAt (fun w => (J (pt w t)).im) (0:ℝ) y :=
    (hi _ hy) ▸ hor (hd _ hy)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => (0:ℝ)) (f := fun w => (J (pt w t)).im)
    hp intervalIntegrable_const
  exact (sub_eq_zero.mp (show (J (pt b t)).im - (J (pt a t)).im = 0 by
    simpa using he.symm)).symm

theorem rise {a : ℝ} {F : ℂ → ℂ}
    (hd : ∀ y ∈ Icc 0 π, HasDerivAt J (F (pt a y)) (pt a y))
    (hc : ContinuousOn (fun y => (F (pt a y)).re) (Icc 0 π)) :
    (J (pt a π)).im - (J (pt a 0)).im = ∫ y in Ioo 0 π, (F (pt a y)).re := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le pi_pos.le]
  have hd' (y : ℝ) (hy : y ∈ [[0,π]]) := vert (hd y (by
    rwa [uIcc_of_le pi_pos.le] at hy))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
    (hc.intervalIntegrable_of_Icc pi_pos.le)).symm

theorem ftc {g h : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 π))
    (hd : ∀ t ∈ Ioo 0 π, HasDerivAt g (h t) t)
    (hp : ∀ t ∈ Ioo 0 π, 0 ≤ h t) :
    IntegrableOn h (Ioo 0 π) ∧ (∫ t in Ioo 0 π, h t) = g π - g 0 := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hp
  refine ⟨hi.mono_set Ioo_subset_Ioc_self,?_⟩
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le pi_pos.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).2 hi)

end Contour

end
end HeatKernel.FirstFoot
