/-
Taking a time primitive trades the time derivative for a constant source term.
-/
import PolarHeat.FieldPrimitive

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
include ev v

theorem Evolution.primitive_space (hl : Positive l) (ha : 0 < a) (hs : 0 < s) :
    Twice E (primitive E μ A a s) ∧
      laplacian E (primitive E μ A a s) = fun x => field E μ A (a+s) x - field E μ A a x := by
  have hb := le_add_of_nonneg_right hs.le (a:=a)
  letI : Nonempty (Set.Icc a (a+s)) := ⟨⟨a,le_rfl,hb⟩⟩
  obtain ⟨W,hW,e⟩ := ev.density_family v hl (τ:=(⟨Subtype.val,continuous_subtype_val⟩ :
    C(Set.Icc a (a+s),ℝ))) (fun i => ha.trans_le i.property.1)
  let c : C(ℝ,Set.Icc a (a+s)) := ⟨Set.projIcc a _ hb,continuous_projIcc⟩
  have he : ⇑(primitive E μ A a s) = timeInt c a (a+s) ∘ W := by
    funext x
    have hi := (ev.path_cont v hl ha).intervalIntegrable (μ:=volume) a (a+s)
    refine ((ContinuousMap.evalCLM ℝ (M:=ℝ) x).intervalIntegral_comp_comm hi).symm.trans ?_
    rw [Function.comp_apply,timeInt_apply]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hb] at hr
    change Vary.pack (field E μ A) (max a r) x = W x (Set.projIcc a (a+s) hb r)
    rw [max_eq_right hr.1,ev.pack_field v hl (ha.trans_le hr.1),Set.projIcc_of_mem hb hr]
    exact (e x ⟨r,hr⟩).symm
  rw [he]
  exact ⟨twice_smooth ((timeInt c a (a+s)).contMDiff.comp hW),
    (ev.integrated v hl ha hb (Set.right_mem_Icc.mpr hb) hW e).symm⟩

end
end PolarHeat.Riemann.Diffusion
