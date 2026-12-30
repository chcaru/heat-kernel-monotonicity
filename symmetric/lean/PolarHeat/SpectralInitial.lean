/-
Uniform contraction and continuity up to time zero by approximation in the uniform norm.
-/
import PolarHeat.FiniteSolution
import PolarHeat.HeatComparison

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

theorem functional (ht : 0 ≤ t) (x : X) :
    Continuous (fun f : C(X,ℝ) => action μ D.heat f t x) := by
  rcases ht.eq_or_lt with ht|ht
  · simpa [← ht,action] using! (ContinuousMap.evalCLM ℝ (M := ℝ) x).continuous
  let K : C(X,ℝ) := ⟨D.heat t x,D.row ht x⟩
  let lift := (ContinuousMap.toLp 2 μ ℝ : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ)
  have he (f : C(X,ℝ)) : action μ D.heat f t x = ⟪lift K,lift f⟫ := by
    rw [action,if_neg ht.ne']
    exact (l2_pair μ K f).symm
  simp_rw [he]
  exact continuous_const.inner lift.continuous

variable [Nonempty X]

lemma contract (ht : 0 ≤ t) (x : X) (f : C(X,ℝ)) :
    |action μ D.heat f t x| ≤ ‖f‖ := by
  have hc : IsClosed {u : C(X,ℝ) | |action μ D.heat u t x| ≤ ‖u‖} :=
    isClosed_le (D.functional ht x).abs continuous_norm
  apply closure_minimal _ hc (D.law.dense E f)
  intro u hu
  have h := D.finite_solution hu
  refine abs_le.mpr ⟨(constant (-‖u‖)).compare h ?_ ht x,h.compare (constant ‖u‖) ?_ ht x⟩
  · intro y
    simpa [action] using (abs_le.mp (show |u y| ≤ ‖u‖ from u.norm_coe_le_norm y)).1
  intro y
  simpa [action] using (le_abs_self (u y)).trans (u.norm_coe_le_norm y)

lemma change_data (ht : 0 ≤ t) (x : X) (f g : C(X,ℝ)) :
    dist (action μ D.heat f t x) (action μ D.heat g t x) ≤ dist f g := by
  have he := D.plus (f-g) g ht x
  rw [sub_add_cancel] at he
  rw [Real.dist_eq,he,add_sub_cancel_right,dist_eq_norm]
  exact D.contract ht x _

open Metric

theorem strip (f : C(X,ℝ)) :
    ContinuousOn (Function.uncurry (action μ D.heat f)) (Set.Ici (0:ℝ) ×ˢ Set.univ) := by
  intro a ha
  apply continuousWithinAt_iff.mpr
  intro ε he
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp (D.law.dense E f) (ε/3) h3
  obtain ⟨δ,hδ,hc⟩ := continuousWithinAt_iff.mp ((D.finite_solution hg).continuous a ha) _ h3
  refine ⟨δ,hδ,fun b hb hba => ?_⟩
  let u (f : C(X,ℝ)) := Function.uncurry (action μ D.heat f)
  have h₁ : dist (u f b) (u g b) ≤ dist f g := D.change_data hb.1 _ _ _
  have h₂ : dist (u g b) (u g a) < ε/3 := hc hb hba
  have h₃ : dist (u f a) (u g a) ≤ dist f g := D.change_data ha.1 _ _ _
  exact (dist_triangle (u f b) (u g b) (u f a)).trans_lt (by
    linarith [dist_triangle_right (u g b) (u f a) (u g a)])

end Decomposition

end
end PolarHeat.Riemann.Modes
