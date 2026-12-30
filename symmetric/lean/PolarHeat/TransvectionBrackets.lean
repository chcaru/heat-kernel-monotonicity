/-
Use conjugated translations and their derivatives to obtain invariance under the connected isometry stabilizer.
-/
import PolarHeat.TransvectionCorrection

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

theorem infinitesimal_pole (w : TangentSpace 𝓘(ℝ,E) x) :
    ⁅(R.pair h x).P v,(R.pair h x).P w⁆ ∈ ((R.orbit h x).preserve hf).generators := by
  apply ((R.orbit h x).preserve hf).contains_brackets _ v w
  intro a b'
  let M := R.pair h x
  let U := M.travel a
  let c := fun t : ℝ => U * flow (M.P b') t * star U
  have hs : ContDiff ℝ ∞ c := by
    have ht : ContDiff ℝ ∞ (flow (M.P b')) :=
      MatrixFlow.smooth.comp (contDiff_id.smul contDiff_const)
    exact (contDiff_const.mul ht).mul contDiff_const
  have hd : HasDerivAt c (U * M.P b' * star U) 0 :=
    ((init _).const_mul U).mul_const (star U)
  have hu : U ∈ h.group := M.travel_mem _
  have hv : star U ∈ h.group := M.inv hu
  apply R.split_transvection h x hf hi hs (by simp [c,(M.unitary hu).1]) hd
  · exact fun t => M.mul (M.mul hu (M.path (M.mem _) _)) hv
  intro t
  rw [show c t = U * M.travel (t • b') * M.travel (-a) by rw [M.travel_smul,M.travel_neg]]
  exact R.moves_by_transvection h _ (M.mul hu (M.travel_mem _))
    (R.moves_by_transvection h _ hu (R.travel_transvection h x a) _ (M.travel_mem _)
      (R.travel_transvection h x _)) _ (M.travel_mem _) (R.travel_transvection h x _)

include hf in
theorem rotation_of_pole {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    (ha : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)] :
    (R.orbit h x).RotInvariant f := by
  letI := (R.metricRoots h x ha).discrete
  letI := (R.metricRoots h x ha).full
  exact (R.orbit h x).bracket_invariant ha hf (fun v w => R.infinitesimal_pole h x v hf hi w)
end Reflections

end
end PolarHeat.Riemann
