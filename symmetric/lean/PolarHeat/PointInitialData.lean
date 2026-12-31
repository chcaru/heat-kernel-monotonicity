/-
The weak equation implies uniform convergence to continuous initial data.
-/
import PolarHeat.WeakPointFlow

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]
open Geometry Metric

namespace PointFlow
variable (P : PointFlow E X) {t : ℝ}

lemma initial_estimate (f : C(X,ℝ)) (u : domain E X) (ht : 0 ≤ t) (x : X) :
    dist (P.read f t x) (f x) ≤ 2 * ‖f-u.val‖ + ‖generator E X u‖ * t := by
  have h₁ : dist (P.read f t x) (P.read u.val t x) ≤ ‖f-u.val‖ := by
    rw [read,read,dist_eq_norm,← map_sub]
    exact ((P.S x t).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (P.contract x t))
  have h₂ : dist (P.read u.val t x) (u.val x) ≤ ‖generator E X u‖ * t := by
    rcases ht.eq_or_lt with rfl|h
    · simp [at_zero]
    rw [dist_eq_norm]
    have he : ‖ContinuousMap.evalCLM ℝ (M:=ℝ) x‖ ≤ 1 := positive_eval x
    exact ((P.good x).increment h u).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) he) h.le)
  have h₃ : dist (u.val x) (f x) ≤ ‖f-u.val‖ := by
    rw [dist_comm,dist_eq_norm]
    exact (f-u.val).norm_coe_le_norm x
  linarith only [dist_triangle (P.read f t x) (P.read u.val t x) (f x),
    dist_triangle (P.read u.val t x) (u.val x) (f x),h₁,h₂,h₃]

lemma initial (f : C(X,ℝ)) (x : X) :
    ContinuousWithinAt (Function.uncurry (P.read f)) (Set.Ici (0:ℝ) ×ˢ Set.univ) (0,x) := by
  letI : Nonempty X := ⟨x⟩
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg,he⟩ := Metric.mem_closure_iff.mp (dense_domain E X f) (ε/3)
    (by positivity)
  let u : domain E X := ⟨g,hg⟩
  rw [dist_eq_norm] at he
  have hc : Continuous (fun p : ℝ × X =>
      2 * ‖f-u.val‖ + ‖generator E X u‖ * p.1 + dist (f p.2) (f x)) := by fun_prop
  have ht : 2 * ‖f-u.val‖ + ‖generator E X u‖ * 0 + dist (f x) (f x) < ε := by
    rw [mul_zero,add_zero,dist_self,add_zero]
    change 2 * ‖f-g‖ < _
    linarith
  filter_upwards [self_mem_nhdsWithin,hc.continuousWithinAt.eventually
    (gt_mem_nhds ht)] with p hp hv
  simp only [Function.uncurry_apply_pair,at_zero]
  exact (dist_triangle _ (f p.2) _).trans_lt
    ((add_le_add_left (P.initial_estimate f u hp.1 p.2) _).trans_lt hv)

end PointFlow

end
end PolarHeat.Riemann.Diffusion
