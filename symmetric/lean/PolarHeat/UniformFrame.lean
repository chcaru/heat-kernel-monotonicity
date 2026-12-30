/-
Control of coordinate reconstruction and its variation near each pole.
-/
import PolarHeat.StableDifferentiation

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Reflections
variable (R : Reflections E X) (p : X)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

open Modes

variable {f : C(X,ℝ)} {W : Submodule ℝ C(X,ℝ)}

structure Patch (z : E) (K : ℝ) : Prop where
  positive : 1 ≤ K
  regular : ∀ f : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f → ContDiffAt ℝ ∞ (inChart E f p) z
  generator : DifferentiableAt ℝ (R.generator p) z
  bound : ‖fderiv ℝ (R.generator p) z‖ ≤ K
  invertible : (R.generator p z).IsInvertible
  inverse : ‖R.inverseFrame p z‖ ≤ K
  recover : ∀ᶠ y in 𝓝 z, ∀ f : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
    fderiv ℝ (inChart E f p) y = (R.slopes p f ((chartAt E p).symm y)).comp
      (R.inverseFrame p y) ∧ (R.generator p y).IsInvertible
  control : ∀ f : C(X,ℝ), ∀ B : ℝ, 0 ≤ B →
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f → (∀ x y, |f x - f y| ≤ B * dist x y) →
    ∀ x v, |R.slopes p f x v| ≤ K * B * ‖v‖

theorem patch_exists : ∃ K : ℝ, ∀ᶠ z in 𝓝 (chartAt E p p), R.Patch p z K := by
  obtain ⟨C,hC,h⟩ := R.stable_estimate p
  let e := chartAt E p
  let a := e p
  let L := R.inverseFrame p
  let D := fderiv ℝ (R.generator p)
  let K := max (max 1 C) (max (‖D a‖+1) (‖L a‖+1))
  have hd : ‖D a‖ < K := lt_of_lt_of_le (lt_add_one _) (le_max_of_le_right (le_max_left _ _))
  have hl : ‖L a‖ < K := lt_of_lt_of_le (lt_add_one _) (le_max_of_le_right (le_max_right _ _))
  have hg : ContDiffAt ℝ 1 (R.generator p) a := (R.gen_smooth p).of_le (by simp)
  have hp := hg.continuousAt_fderiv one_ne_zero
  refine ⟨K,?_⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source E p)),
    (R.near p).eventually_nhds,(R.express p).eventually_nhds,hg.eventually (by norm_num),
    hp.norm.eventually (gt_mem_nhds hd),
    (R.inverseFrame_smooth p).continuousAt.norm.eventually (gt_mem_nhds hl)]
    with z hz hi hr hg' hd' hl'
  refine ⟨le_max_of_le_left (le_max_left _ _),?_,hg'.differentiableAt one_ne_zero,
    hd'.le,hi.self_of_nhds,hl'.le,?_,?_⟩
  · intro f hf
    exact contMDiffAt_iff_contDiffAt.mp ((hf _).comp z
      (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hz)))
  · filter_upwards [hr,hi] with y hy hy' f hf using ⟨hy f hf,hy'⟩
  · intro f B hB hf hL x v
    exact (h f B hB hf hL x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hB) (norm_nonneg _))
end Reflections

end
end PolarHeat.Riemann
