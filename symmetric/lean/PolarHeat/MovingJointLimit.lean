/-
Joint continuity in both endpoints on the moving pole chart.
-/
import PolarHeat.JointObservation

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

open Moving Moving.Patch
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}
    {χ : E → ℝ} {S : Set E} {a : E} {x y : X} {n : ℕ}
    (b : Moving.Patch x G F Z r d χ S)
include b
theorem joint_observation (hn : halfDim E < n) (ht : 0 < t) (ha : a ∈ S)
    (hc : a ∈ (chartAt E x).target) (y : X) :
    ContinuousAt (fun q : X × E => reading E (P.S q.1 t) ((chartAt E x).symm q.2)) (y,a) := by
  have h₀ : 0 < -halfDim E + ((n+1:ℕ):ℝ) := by push_cast; linarith
  have h₁ : ContinuousAt (fun q : X × E => Moving.Patch.profile G F r χ (n+1) q.2 t q.1) (y,a) :=
    ((b.profile_smooth ht ha (n+1) 0).continuousAt.comp (f:=fun q : X × E => (t,q.2))
      (continuousAt_const.prodMk continuousAt_snd)).eval continuousAt_fst
  have h₂ := Vary.packed b.domain
    (fun _ h z => b.slab_regular (t:=t) (n:=n+1) (m:=0) (by simpa using h₀) h z)
  have h₃ : ContinuousAt (fun q : X × E =>
      P.feedback ht.le q.1 (Vary.pack (slab G F r χ (n+1) t) q.2)) (y,a) :=
    (P.feedback_continuous v ht.le).continuousAt.comp
      (f:=fun q : X × E => (q.1,Vary.pack (slab G F r χ (n+1) t) q.2)) (continuousAt_fst.prodMk
      ((h₂.continuousAt (b.domain.mem_nhds ha)).comp (f:=@Prod.snd X E) (x:=(y,a)) continuousAt_snd))
  apply (h₁.sub h₃).congr
  filter_upwards [continuousAt_snd.eventually (b.domain.mem_nhds ha),
    continuousAt_snd.eventually ((chartAt E x).open_target.mem_nhds hc)] with q h h'
  exact (P.probe_formula b hn ht h h' q.1).symm

end PointFlow

end
end PolarHeat.Riemann.Diffusion
