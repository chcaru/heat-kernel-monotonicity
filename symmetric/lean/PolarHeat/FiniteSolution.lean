/-
The proposed kernel solves the Cauchy problem for the dense spectral span.
-/
import PolarHeat.ModeEvolution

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

lemma row (ht : 0 < t) (x : X) : Continuous (D.heat t x) :=
  (D.heat_continuous ht).comp (continuous_const.prodMk continuous_id)

lemma plus (f g : C(X,ℝ)) (ht : 0 ≤ t) (x : X) :
    action μ D.heat (f + g : C(X,ℝ)) t x = action μ D.heat f t x +
      action μ D.heat g t x := by
  rcases ht.eq_or_lt with hs|hs
  · simp [action,← hs]
  simp only [action,if_neg hs.ne',ContinuousMap.add_apply,mul_add]
  exact integral_add (Walk.int ((D.row hs x).mul f.continuous) μ)
    (Walk.int ((D.row hs x).mul g.continuous) μ)

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma single_solution (h : f ∈ space E X r) :
    Solution E (fun t x => f x * Real.exp (-r*t)) where
  continuous := ((f.continuous.comp continuous_snd).mul
    (continuous_const.mul continuous_fst).rexp).continuousOn
  twice _ _ x := (twice_smooth (smooth h.1) x).mul contDiffAt_const
  equation t _ x := by
    have hd := (((hasDerivAt_id' t).const_mul (-r)).exp).const_mul (f x)
    refine hd.congr_deriv ?_
    rw [show (fun y => f y * Real.exp (-r*t)) =
      (fun y => Real.exp (-r*t) * f y) from funext fun _ => mul_comm _ _,
      laplacian_smul (twice_smooth (smooth h.1)),neg_eq_iff_eq_neg.mp (h.2 x)]
    ring

theorem finite_solution (h : f ∈ ⨆ r, space E X r) :
    Solution E (action μ D.heat f) := by
  refine Submodule.iSup_induction (space E X)
    (motive := fun f => Solution E (action μ D.heat f)) h ?_ ?_ ?_
  · intro r f h
    have hs := single_solution h
    have he (t) (ht : 0 ≤ t) :
        action μ D.heat f t = fun x => f x * Real.exp (-r*t) := by
      rcases ht.eq_or_lt with ht|ht
      · funext x
        simp [← ht,action]
      exact funext (D.single h ht)
    refine ⟨hs.continuous.congr fun z hz => congrFun (he z.1 hz.1) z.2,
      fun t ht => he t ht.le ▸ hs.twice t ht,fun t ht x => ?_⟩
    rw [he t ht.le]
    exact (hs.equation t ht x).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with z hz using congrFun (he z hz.le) x)
  · have he : action μ D.heat (0 : C(X,ℝ)) = fun _ _ => 0 := by
      funext s x
      simp [action]
    rw [he]
    exact constant _
  · intro f g hf hg
    have he (t) (ht : 0 ≤ t) : action μ D.heat (f + g : C(X,ℝ)) t =
        fun x => action μ D.heat f t x + action μ D.heat g t x := funext (D.plus f g ht)
    refine ⟨(hf.continuous.add hg.continuous).congr fun z hz => D.plus f g hz.1 z.2,?_,?_⟩
    · intro t ht
      rw [he t ht.le]
      exact fun x => (hf.twice t ht x).add (hg.twice t ht x)
    intro t ht x
    rw [he t ht.le,laplacian_add (hf.twice t ht) (hg.twice t ht)]
    exact ((hf.equation t ht x).add (hg.equation t ht x)).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with z hz using D.plus f g hz.le x)

end Decomposition

end
end PolarHeat.Riemann.Modes
