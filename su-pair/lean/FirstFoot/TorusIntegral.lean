/-
Differentiation on a fixed compact integration cube. The domination
bound follows from joint continuity of the parameter derivative.
-/
import FirstFoot.TorusTranslate
import Mathlib.Analysis.Calculus.ParametricIntegral

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem integral_deriv {f g : ℝ → Vec n → ℂ} {a b : ℝ} (ha : a < t) (hb : t < b)
    (hf : ∀ r ∈ Set.Icc a b, Continuous (f r))
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc a b ×ˢ Set.univ))
    (hd : ∀ r ∈ Set.Icc a b, ∀ x, HasDerivAt (fun s => f s x) (g r x) r) :
    HasDerivAt (fun s => ∫ x, f s x ∂cube n) (∫ x, g t x ∂cube n) t := by
  have ht : t ∈ Set.Icc a b := ⟨ha.le,hb.le⟩
  have hc : Continuous (g t) := hg.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht,Set.mem_univ x⟩)
  have hs := (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := (0:Vec n)) (b := 1))
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)))
  have hnb := Icc_mem_nhds ha hb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := cube n) (F := f) (F' := g) (bound := fun _ => C) hnb ?_
    (cube_int (hf t ht)) hc.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [hnb] with r hr
    exact (hf r hr).aestronglyMeasurable
  · filter_upwards [cube_ae n] with x hx
    exact fun r hr => hC (r,x) ⟨hr,hx⟩
  · exact Eventually.of_forall fun x r hr => hd r hr x

end
end HeatKernel.FirstFoot.Torus
