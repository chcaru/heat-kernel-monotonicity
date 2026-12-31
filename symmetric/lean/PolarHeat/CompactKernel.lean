/-
Existence of the classical integral kernel on every compact Riemannian manifold with a given probability volume.
-/
import PolarHeat.MovingJointLimit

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
variable (P : PointFlow E X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (v : ProbabilityVolume E μ) {t : ℝ}

include v

theorem joint (ht : 0 < t) : Continuous (Function.uncurry (P.kernel μ t)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨y,x⟩
  obtain ⟨G,F,Z,r,d,h⟩ := moving (E:=E) x
  obtain ⟨χ,S,b⟩ := h.patch
  obtain ⟨n,hn⟩ := exists_nat_gt (halfDim E)
  have hx := mem_chart_source E x
  have h₁ := P.joint_observation v b hn ht b.center ((chartAt E x).map_source hx) y
  have h₀ : ContinuousAt (fun q : X × X => (q.1,chartAt E x q.2)) (y,x) :=
    continuousAt_fst.prodMk (((chartAt E x).continuousAt hx).comp
      (x:=(y,x)) (f:=@Prod.snd X X) continuousAt_snd)
  have h₂ : ContinuousAt (fun q : X × X => reading E (P.S q.1 t) q.2) (y,x) := by
    apply (h₁.comp (x:=(y,x)) (f:=fun q : X × X => (q.1,chartAt E x q.2)) h₀).congr
    filter_upwards [continuousAt_snd.eventually ((chartAt E x).open_source.mem_nhds hx)] with q hq
    simp only [Function.comp_apply,(chartAt E x).left_inv hq]
  have h₃ : ContinuousAt (fun q : X × X => reading E (functional μ 1) q.2) (y,x) :=
    ((volume_smooth v).continuous.comp continuous_snd).continuousAt
  have h₄ := h₃.inv₀ (mass_pos v x).ne'
  exact h₄.mul h₂

theorem classical : HeatKernel E μ (P.kernel μ) :=
  ⟨v,fun _ => P.joint v,fun f hf => P.cauchy v ⟨f,hf⟩⟩

theorem exists_classical [Nonempty X] : ∃ K : ℝ → X → X → ℝ, HeatKernel E μ K := by
  obtain ⟨B⟩ := points E X
  exact ⟨_,B.classical v⟩

end PointFlow

end
end PolarHeat.Riemann.Diffusion
