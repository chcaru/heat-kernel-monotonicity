/-
The densities form a continuous trajectory in the uniform norm for positive times.
-/
import PolarHeat.ClassicalField

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

open Geometry

include ev v

theorem Evolution.pack_field (hl : Positive l) (ht : 0 < t) :
    ⇑(Vary.pack (field E μ A) t) = field E μ A t := by
  unfold Vary.pack
  rw [dif_pos (ev.smooth_field v hl ht).continuous]
  rfl

theorem Evolution.trajectory (hl : Positive l) :
    ContinuousOn (Vary.pack (field E μ A)) (Set.Ioi 0) := by
  intro s hs
  change 0 < s at hs
  let a := s/2
  let b := s+1
  have ha : 0 < a := half_pos hs
  have h₁ : a < s := half_lt_self hs
  have h₂ : s < b := lt_add_one _
  have hab := h₁.le.trans h₂.le
  letI : Nonempty (Set.Icc a b) := ⟨⟨s,h₁.le,h₂.le⟩⟩
  obtain ⟨W,hW,e⟩ := ev.density_family v hl (τ:=(⟨Subtype.val,continuous_subtype_val⟩ :
    C(Set.Icc a b,ℝ))) (fun i => ha.trans_le i.property.1)
  let c : C(ℝ,Set.Icc a b) := ⟨Set.projIcc a b hab,continuous_projIcc⟩
  let H : C(ℝ,C(X,ℝ)) :=
    (show C(ℝ × X,ℝ) from ⟨fun p => W p.2 (c p.1),
      (hW.continuous.comp continuous_snd).eval (c.continuous.comp continuous_fst)⟩).curry
  apply ContinuousAt.continuousWithinAt
  apply H.continuous.continuousAt.congr
  filter_upwards [Icc_mem_nhds h₁ h₂] with r hr
  ext y
  rw [ev.pack_field v hl (ha.trans_le hr.1)]
  change W y (Set.projIcc a b hab r) = _
  rw [Set.projIcc_of_mem _ hr,e]
  rfl

end
end PolarHeat.Riemann.Diffusion
