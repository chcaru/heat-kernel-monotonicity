/-
Correct a smooth arc of transvections by a radial translation and split its infinitesimal generator.
-/
import PolarHeat.StabilizerArc

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

open SymmetricPair Set
variable {Z : Type} {f : X → Z}

variable [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    [TopologicalSpace Z] [T2Space Z] (hf : Continuous f) (hi : PoleInvariant R.s x f)
include hi

theorem split_transvection {c : ℝ → H →L[ℝ] H} (hs : ContDiff ℝ ∞ c) (hc : c 0 = 1)
    (hd : HasDerivAt c A 0) (hg : ∀ t, c t ∈ h.group)
    (ht : ∀ t, h.move (c t) ∈ transvections R.s) :
    A ∈ ((R.orbit h x).preserve hf).generators ⊔ (R.pair h x).P.range := by
  let M := R.pair h x
  let q := R.orbit h x
  have hu : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun t => h.move (c t) x) :=
    h.move_smooth (contMDiff_iff_contDiff.mpr hs) hg contMDiff_const
  obtain ⟨z,hz,h₀,he⟩ := R.lift_at_origin h x (hu 0) (by simp [hc,h.move_one])
  apply (q.preserve hf).split hc hd (z := fun t => -z t) (by simp [h₀])
    (hz.neg.differentiableAt (by simp)).hasDerivAt
  apply R.preserves_arc h x hf hi
  · have hv : ContDiffAt ℝ ∞ (fun t => M.travel (-z t)) 0 :=
      MatrixFlow.smooth.contDiffAt.comp _ (M.P.contDiff.contDiffAt.comp _ hz.neg)
    exact hv.mul hs.contDiffAt
  · simp [h₀,(R.pair h x).travel_zero,hc]
  · exact fun t => M.mul (M.travel_mem _) (hg _)
  · exact fun t => R.moves_by_transvection h _ (M.travel_mem _) (R.travel_transvection h x _)
      _ (hg t) (ht t)
  filter_upwards [he] with t he'
  rw [h.move_mul (M.travel_mem _) (hg _),← he']
  change q.move (M.travel (-z t)) (q.exp (z t)) = _
  rw [M.travel_neg]
  exact q.inverse (M.travel_mem _) q.o
end Reflections

end
end PolarHeat.Riemann
