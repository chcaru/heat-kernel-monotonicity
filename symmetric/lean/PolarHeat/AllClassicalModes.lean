/-
The real mode spaces contain all classical C² eigenfunctions, with no invariance condition.
-/
import PolarHeat.InvariantParts
import PolarHeat.ManifoldGreen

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

include D
theorem full_space (h : ProbabilityVolume E μ) :
    f ∈ space E X r ↔ Twice E f ∧ ∀ x, -laplacian E f x = r * f x := by
  refine ⟨fun hm => ⟨twice_smooth (smooth hm.1),hm.2⟩,?_⟩
  rintro ⟨hf,he⟩
  haveI : Nonempty X := by
    obtain ⟨x,-⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
    exact ⟨x⟩
  apply D.isolated
  intro i hi
  let g := D.part i f
  have hg : g ∈ space E X i.1 := D.system i _
  have ha (x) : laplacian E f x = -r * f x := by rw [neg_mul,← he,neg_neg]
  have hb (x) : laplacian E g x = -i.1 * g x := by rw [neg_mul,← hg.2,neg_neg]
  have ht := h.green hf (twice_smooth (smooth hg.1))
  simp only [ha,hb,mul_left_comm (f _) (-i.val),mul_left_comm (g _) (-r),
    mul_comm (f _) (g _),integral_const_mul] at ht
  exact (mul_eq_zero.mp (show (-i.1 - -r) * (∫ x, g x * f x ∂μ) = 0 by
    rw [sub_mul,sub_eq_zero]; exact ht)).resolve_left
    (sub_ne_zero.mpr (mt neg_inj.mp hi))

end Decomposition

end
end PolarHeat.Riemann.Modes
