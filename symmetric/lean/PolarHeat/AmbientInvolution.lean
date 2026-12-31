/-
A motion induced by an orthogonal involution and reversing the tangent at a fixed point is a geodesic symmetry.
-/
import PolarHeat.ChordPathMetric

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ChordAtlas

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    {b : X → H} {f : X → X} {A : H →L[ℝ] H}

namespace Induced
variable (h : Induced E b)
include h
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]

omit [IsRiemannianManifold 𝓘(ℝ,E) X] in
lemma injective (x : X) : Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b x) := by
  intro u v he
  have hv := h.norm x (u-v)
  rw [map_sub,he,sub_self] at hv
  change ‖(0:H)‖ = _ at hv
  rw [norm_zero] at hv
  exact sub_eq_zero.mp (norm_eq_zero.mp hv.symm)

lemma involution {x : X} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (he : ∀ x, b (f x) = A (b x)) (hi : ∀ v, ‖A v‖ = ‖v‖)
    (hu : Function.Involutive f) (hx : f x = x)
    (ha : ∀ v : TangentSpace 𝓘(ℝ,E) x,
      A (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b x v) = - mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b x v) :
    ∃ s : X ≃ᵢ X, (s : X → X) = f ∧ AtPoint E x s := by
  have ht := h.preserves hf he hi
  have hs : Isometry f := by
    apply Isometry.of_dist_eq
    intro y z
    exact le_antisymm (ht.short y z) (by simpa only [hu y,hu z] using ht.short (f y) (f z))
  refine ⟨⟨hu.toPerm,hs⟩,rfl,hx,hu,hf,fun v => ?_⟩
  apply h.injective x
  have hd := h.tangent hf he x v
  rw [ha,hx] at hd
  rw [map_neg]
  exact hd

end Induced

end ChordAtlas
end
end PolarHeat.Riemann
