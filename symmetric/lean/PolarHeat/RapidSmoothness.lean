/-
Recover chart derivatives from the moving isometries and iterate to every finite order.
-/
import PolarHeat.RapidDifferentiation
import PolarHeat.FrameSmoothness

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

variable {U : Rate E X → C(X,ℝ)} {u : X → ℝ} {x : X}

namespace Rapid
variable {D} (a : D.Rapid U) (s : Symmetric E X)
    (hh : ∀ x, HasSum (fun i => U i x) (u x)) (R : Reflections E X) (p : X)
include a s hh

theorem slope_sum (v : E) :
    ∃ Y, D.Rapid Y ∧
      (fun z => fderiv ℝ (inChart E u p) z (R.generator p z v)) =ᶠ[𝓝 (chartAt E p p)]
        inChart E (∑' i, Y i : C(X,ℝ)) p := by
  obtain ⟨Y,hy,he⟩ := a.differentiate s R p v
  obtain ⟨K,hK⟩ := R.patch_exists p
  refine ⟨Y,hy,?_⟩
  filter_upwards [a.first_series s hh R p,hK] with z hz hp
  have hu := (ContinuousLinearMap.apply ℝ ℝ (R.generator p z v)).hasSum hz.2
  have hv := ContinuousMap.hasSum_apply hy.uniform.hasSum ((chartAt E p).symm z)
  apply HasSum.unique hu
  apply hv.congr_fun
  intro i
  obtain ⟨h₁,h₂⟩ := hp.recover.self_of_nhds _ (smooth (a.mode i).1)
  symm
  change Y i ((chartAt E p).symm z) = fderiv ℝ (inChart E (U i) p) z _
  rw [he,h₁,ContinuousLinearMap.comp_apply,Reflections.inverseFrame,h₂.inverse_apply_eq.mpr rfl]

include R in
set_option maxHeartbeats 460000 in
theorem smooth_order (m : ℕ) : ContDiffAt ℝ m (inChart E u p) (chartAt E p p) := by
  induction m generalizing U u with
  | zero =>
    exact (D.series s a.mode hh (a.summable 2) p).twice.of_le (by simp)
  | succ m ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    let G := fun z => (fderiv ℝ (inChart E u p) z).comp (R.generator p z)
    have hg : ContDiffAt ℝ m G (chartAt E p p) := by
      apply smooth_by_values
      intro v
      obtain ⟨Y,hy,he⟩ := a.slope_sum s hh R p v
      exact (ih hy (fun x => ContinuousMap.hasSum_apply hy.uniform.hasSum x)).congr_of_eventuallyEq he
    refine ⟨fun z => (G z).comp (R.inverseFrame p z),?_,
      hg.clm_comp ((R.inverseFrame_smooth p).of_le (WithTop.coe_le_coe.mpr le_top))⟩
    obtain ⟨K,hK⟩ := R.patch_exists p
    refine ⟨_,(a.first_series s hh R p).and hK,fun z hz => ?_⟩
    obtain ⟨⟨hd,_⟩,hp⟩ := hz
    have he : (G z).comp (R.inverseFrame p z) = fderiv ℝ (inChart E u p) z := by
      ext v
      simp only [G,ContinuousLinearMap.comp_apply,Reflections.inverseFrame]
      exact congrArg (fderiv ℝ (inChart E u p) z) (hp.invertible.inverse_apply_eq.mp rfl).symm
    change HasFDerivAt _ ((G z).comp (R.inverseFrame p z)) z
    rw [he]
    exact hd.hasFDerivAt
end Rapid

end Decomposition

end
end PolarHeat.Riemann.Modes
