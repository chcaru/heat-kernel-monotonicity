/-
A continuous function belongs to every uniformly closed subspace containing all its spectral projections.
-/
import PolarHeat.SpectralInitial
import PolarHeat.DampedModes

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

theorem damped_converges (f : C(X,ℝ)) (ht : 0 < t) : Summable (D.damped f t) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ ((D.heat_trace ht).mul_right ‖f‖)
  intro i
  rw [damped,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (D.part_bound i f) (Real.exp_pos _).le).trans_eq (by ring)

theorem closed_parts [Nonempty X] (f : C(X,ℝ)) (h : IsClosed (W : Set C(X,ℝ)))
    (hm : ∀ i, D.part i f ∈ W) : f ∈ W := by
  let u : C(ℝ × X,ℝ) := ⟨fun z => action μ D.heat f (max z.1 0) z.2,
    (D.strip f).comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
      (fun z => ⟨le_max_right z.1 (0:ℝ),Set.mem_univ _⟩)⟩
  have hz : u.curry 0 = f := by
    ext x
    change action μ D.heat f (max 0 0) x = _
    simp [action]
  rw [← hz]
  apply h.mem_of_tendsto (u.curry.continuous.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  have hs : HasSum (D.damped f a) (u.curry a) := by
    convert (D.damped_converges f ha').hasSum using 1
    ext x
    rw [← ContinuousMap.tsum_apply (D.damped_converges f ha')]
    change action μ D.heat f (max a 0) x = _
    simp only [max_eq_left ha'.le,damped_apply]
    exact (D.action_sum f ha' x).tsum_eq.symm
  exact h.mem_of_tendsto hs (Eventually.of_forall fun s =>
    Submodule.sum_mem W fun i _ => W.smul_mem _ (hm i))

end Decomposition

end
end PolarHeat.Riemann.Modes
