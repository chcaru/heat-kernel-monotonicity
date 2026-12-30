/-
Exact action on eigenfunctions and the sup norm bound for projections.
-/
import PolarHeat.SpectralFlow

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
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}
omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [μ.IsOpenPosMeasure] in
lemma same (i : Rate E X) (h : f ∈ space E X i.1) : D.part i f = f := by
  ext x
  rw [D.part_eq]
  exact (D.p i).reproduce _ h

lemma different (i : Rate E X) (h : f ∈ space E X r) (hi : i.1 ≠ r) : D.part i f = 0 := by
  ext x
  rw [D.part_eq]
  exact D.law.orthogonal (D.system i _) h hi

omit [μ.IsOpenPosMeasure] in
lemma part_bound (i : Rate E X) (f : C(X,ℝ)) :
    ‖D.part i f‖ ≤ D.size i * ‖f‖ := by
  have hn : 0 ≤ D.size i := by unfold size; positivity
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [D.part_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hc : Continuous (fun y => D.kernel i x y * f y) :=
    (D.kernel i x).continuous.mul f.continuous
  refine (integral_mono (Walk.int hc.norm μ) (integrable_const (D.size i * ‖f‖)) ?_).trans_eq
    (by simp)
  intro y
  simp only [norm_mul,Real.norm_eq_abs (D.kernel i x y)]
  exact mul_le_mul (D.kernel_bound i x y) (f.norm_coe_le_norm y) (norm_nonneg _) hn

theorem single (h : f ∈ space E X r) (ht : 0 < t) (x : X) :
    action μ D.heat f t x = f x * Real.exp (-r*t) := by
  rw [← (D.action_sum f ht x).tsum_eq]
  by_cases hz : f = 0
  · subst f
    simp [D.part_eq]
  let i : Rate E X := ⟨r,(Submodule.ne_bot_iff _).mpr ⟨_,h,hz⟩⟩
  rw [tsum_eq_single i, D.same i h]
  intro j hj
  rw [D.different j h (fun he => hj (Subtype.ext he))]
  simp

end Decomposition

end
end PolarHeat.Riemann.Modes
