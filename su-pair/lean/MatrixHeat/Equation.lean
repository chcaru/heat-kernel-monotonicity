/-
A classical heat flow in group variables. No invariance under
conjugation is required. The group operator is computed by actual
second derivatives along exponentials. Ambient C² witnesses ensure
that integration by parts applies at each positive time.
-/
import MatrixHeat.Pole

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

def Regular (f : SU n → ℝ) : Prop :=
  ∃ F : Mat n → ℂ, ContDiff ℝ 2 F ∧ ∀ g : SU n, F g.val = (f g:ℂ)

theorem Regular.cont {f : SU n → ℝ} (h : Regular f) : Continuous f := by
  obtain ⟨F,hf,he⟩ := h
  have hc : Continuous (fun g : SU n => (F g.val).re) :=
    Complex.continuous_re.comp (hf.continuous.comp continuous_subtype_val)
  simpa only [he,Complex.ofReal_re] using hc

variable {ι : Type} [Fintype ι] {B : ι → Mat n}

def rate (h : Frame B) (f : SU n → ℝ) (g : SU n) : ℝ := (h.operator f g).re

theorem operator_lift (h : Frame B) (b : Fin n) {f : SU n → ℝ} {F : Mat n → ℂ}
    (hf : ContDiff ℝ 2 F) (he : ∀ g : SU n, F g.val = (f g:ℂ)) (g : SU n) :
    h.operator f g = laplace b F g.val := by
  rw [h.laplace b hf,Frame.operator]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [← he]
  rfl

theorem regular_green (hn : 0 < n) (h : Frame B) {f q : SU n → ℝ}
    (hf : Regular f) (hq : Regular q) :
    (∫ g, rate h f g * q g ∂haar hn) = ∫ g, f g * rate h q g ∂haar hn := by
  let b : Fin n := ⟨0,hn⟩
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hq
  have hc : Continuous (fun g : SU n => g.val) := continuous_subtype_val
  have hi := haar_integrable hn (((laplace_cont b hF).mul hQ.continuous).comp hc)
  have hj := haar_integrable hn ((hF.continuous.mul (laplace_cont b hQ)).comp hc)
  have hu := (integral_re hi).trans
    ((congrArg Complex.re (green hn b hF hQ)).trans (integral_re hj).symm)
  change (∫ g : SU n, (laplace b F g.val * Q g.val).re ∂haar hn) =
    ∫ g : SU n, (F g.val * laplace b Q g.val).re ∂haar hn at hu
  simpa only [rate,operator_lift h b hF he,operator_lift h b hQ hq,he,hq,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero] using hu

structure Equation (h : Frame B) (K : ℝ → SU n → ℝ) : Prop where
  regular : ∀ t, 0 < t → Regular (K t)
  joint : ContinuousOn (Function.uncurry K) (Set.Ioi 0 ×ˢ Set.univ)
  operator : ContinuousOn (fun p : ℝ × SU n => rate h (K p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ)
  heat : ∀ t, 0 < t → ∀ g, HasDerivAt (fun r => K r g) (rate h (K t) g) t

theorem equation (hn : 0 < n) (h : Frame B) : Equation h density := by
  have hc := classical hn h
  refine ⟨hc.smooth,?_,Complex.continuous_re.comp_continuousOn hc.continuous,?_⟩
  · have hd : ContinuousOn (fun p : ℝ × SU n => (joint hn (insertGroup p)).re)
        (Set.Ioi 0 ×ˢ Set.univ) :=
      fun p hp => (Complex.continuous_re.continuousAt.comp
        ((joint_smooth hn (insertGroup p) hp.1).continuousAt.comp
          insert_cont.continuousAt)).continuousWithinAt
    exact hd.congr fun p hp => by
      change density p.1 p.2 = (field hn p.1 p.2.val).re
      rw [field_value hn hp.1,Complex.ofReal_re]
  intro t ht g
  simpa only [Complex.ofReal_re,rate] using re_deriv (hc.heat t ht g)

end
end HeatKernel.FirstFoot.MatrixHeat
