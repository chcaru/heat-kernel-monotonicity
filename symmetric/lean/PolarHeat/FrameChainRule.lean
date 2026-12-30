/-
First- and second-derivative formulas in the frame determined by the isometries.
-/
import PolarHeat.UniformFrame

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Reflections
variable {R : Reflections E X} {p : X} {z : E} {K M : ℝ} {f g : C(X,ℝ)}

open Modes

namespace Patch
variable (P : R.Patch p z K)
include P

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

lemma smooth (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) :
    ContDiffAt ℝ 2 (inChart E f p) z := (P.regular _ hf).of_le (by decide)

lemma first (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) {B : ℝ} (hb : 0 ≤ B)
    (hl : ∀ x y, |f x - f y| ≤ B * dist x y) :
    ‖fderiv ℝ (inChart E f p) z‖ ≤ K^2 * B := by
  have hk := zero_le_one.trans P.positive
  have he := (P.recover.self_of_nhds f hf).1
  have hw : ‖R.slopes p f ((chartAt E p).symm z)‖ ≤ K*B :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => P.control f B hb hf hl _ v
  rw [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hw P.inverse (norm_nonneg _) (by positivity)).trans_eq (by ring))

lemma chain (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (u v : E)
    (hg : ∀ x, g x = R.slopes p f x v) :
    second (inChart E f p) z u (R.generator p z v) =
      fderiv ℝ (inChart E g p) z u -
        fderiv ℝ (inChart E f p) z (fderiv ℝ (R.generator p) z u v) := by
  have he : inChart E g p =ᶠ[𝓝 z] fun y =>
      fderiv ℝ (inChart E f p) y (R.generator p y v) := by
    filter_upwards [P.recover] with y hy
    obtain ⟨hh,hi⟩ := hy _ hf
    rw [inChart,hg,hh,ContinuousLinearMap.comp_apply,inverseFrame,
      hi.inverse_apply_eq.mpr rfl]
  have hd := ((P.smooth hf).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.clm_apply (P.generator.hasFDerivAt.clm_apply (hasFDerivAt_const v z))
  rw [he.fderiv_eq,h.fderiv,second]
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add,add_sub_cancel_left]

end Patch
end Reflections

end
end PolarHeat.Riemann
