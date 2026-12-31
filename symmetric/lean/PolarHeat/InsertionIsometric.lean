/-
A factor slice preserves the norm of every tangent vector.
-/
import PolarHeat.SmoothInsertion
import PolarHeat.SplitVelocity

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    {e : X ≃ (∀ i, Y i)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, ChartedSpace (F i) (Y i)]
    [∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i)]
    [∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i) (fun y : Y i =>
      TangentSpace 𝓘(ℝ,F i) y)]

variable (p : Splits (E:=E) (F:=F) e)
include p

theorem Splits.insert_speed (x : X) (i : ι) (y : Y i) (v : TangentSpace 𝓘(ℝ,F i) y) :
    ‖mfderiv 𝓘(ℝ,F i) 𝓘(ℝ,E) (insertAt e x i) y v‖ = ‖v‖ := by
  obtain ⟨c,h⟩ := arc_exists (E:=F i) y v
  have hy := h.start
  subst y
  have hv := h.slope
  subst v
  have hi := ((p.insert_smooth x i) (c 0)).mdifferentiableAt (by simp)
  let g := insertAt e x i ∘ c
  have hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g 0 := hi.comp 0 h.diff
  have hp := speeds e (components.mp p.forward) hd
  simp only [g,Function.comp_apply,insertAt_dist] at hp
  have hu := p.tensor (g 0) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g 0 1) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g 0 1)
  simp only [real_inner_self_eq_norm_sq] at hu
  have he := hu.trans (tendsto_nhds_unique hp (intrinsic_speed h.diff))
  unfold g at he
  rw [mfderiv_comp 0 hi h.diff] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

end ProductMetric

end
end PolarHeat.Riemann
