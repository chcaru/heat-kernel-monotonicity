/-
Complete totally geodesic isometric immersion of Euclidean space, using the geodesic equation.
-/
import PolarHeat.FlatLineSpeed
import PolarHeat.StraightFlatCriterion
import PolarHeat.AffineGeodesicCriterion

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

open Metric Set

attribute [local instance] tangentFinite

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (E) in
def FlatImmersion (f : V → X) :=
  ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f ∧
  (∀ a v w : V, ⟪mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f a v,mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f a w⟫ = ⟪v,w⟫) ∧
  ∀ a v : V, Affine.GeodesicEquation E (fun t : ℝ => f (t • v + a))

theorem immersion_iff : FlatImmersion E f ↔ ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f ∧ Straight f := by
  constructor
  · rintro ⟨hs,hg,hc⟩
    refine ⟨hs,fun a v => ?_⟩
    obtain ⟨d,hd⟩ := Affine.geodesic_iff.mp (hc a v)
    have he := hg a v v
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
    rw [← line_speed hs a v hd,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he] at hd
    exact hd
  rintro ⟨hs,hf⟩
  refine ⟨hs,?_,fun a v => Affine.geodesic_iff.mpr ⟨_,hf a v⟩⟩
  intro a v w
  have hm (z : V) := line_speed hs a z (hf a z)
  let L : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (f a) :=
    ⟨(mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f a).toLinearMap,hm⟩
  exact L.inner_map_map v w

end
end PolarHeat.Riemann
