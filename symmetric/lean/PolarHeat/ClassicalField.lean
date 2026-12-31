/-
A weak heat trajectory with positive initial functional satisfies the classical heat equation pointwise at every positive time.
-/
import PolarHeat.IntegratedField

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

variable {a b s : ℝ}
include v ev

theorem Evolution.equation (hl : Positive l) (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => field E μ A s x) (laplacian E (field E μ A t) x) t := by
  let a := t/2
  let b := t+1
  have ha : 0 < a := half_pos ht
  have h₁ : a < t := half_lt_self ht
  have h₂ : t < b := lt_add_one _
  have hab := h₁.le.trans h₂.le
  letI : Nonempty (Set.Icc a b) := ⟨⟨t,h₁.le,h₂.le⟩⟩
  obtain ⟨W,hW,e⟩ := ev.density_family v hl (τ:=(⟨Subtype.val,continuous_subtype_val⟩ :
    C(Set.Icc a b,ℝ))) (fun i => ha.trans_le i.property.1)
  obtain ⟨z,hz⟩ := spatial hW x
  let c : C(ℝ,Set.Icc a b) := ⟨Set.projIcc a b hab,continuous_projIcc⟩
  have hc := z.continuous.comp c.continuous
  have hd := intervalIntegral.integral_hasDerivAt_right (a:=a) (b:=t)
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : field E μ A t = (ContinuousMap.evalCLM ℝ (M:=ℝ) (c t)) ∘ W := by
    funext y
    have h := e y (c t)
    change W y (Set.projIcc a b hab t) = _ at h
    exact (h.trans (by simp only [c,ContinuousMap.coe_mk,
      Set.projIcc_of_mem hab (show t ∈ Set.Icc a b from ⟨h₁.le,h₂.le⟩)])).symm
  rw [he,hz]
  apply (hd.add_const (field E μ A a x)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds h₁ h₂] with s hs
  have h : field E μ A s x - field E μ A a x = timeInt c a s z :=
    (congrFun (ev.integrated v hl ha hab hs hW e) x).trans (hz _)
  exact sub_eq_iff_eq_add.mp h

end
end PolarHeat.Riemann.Diffusion
