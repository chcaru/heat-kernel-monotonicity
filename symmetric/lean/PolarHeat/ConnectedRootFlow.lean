/-
The whole root flow lies in the connected stabilizer of the pole inside the transvection group.
-/
import PolarHeat.ConjugateRootTravel
import PolarHeat.IsotropyKillingField
import PolarHeat.TravelTransvections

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

open Real
attribute [local instance] tangentFinite

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    (m : (R.pair h x).Flat F) (i : (R.pair h x).Root F)
    {z : TangentSpace 𝓘(ℝ,E) x} (hz : z ∈ (R.pair h x).joint i.val)
include hz

theorem root_transvection (t : ℝ) :
    h.move (flow ((R.pair h x).rotationGen m i z) t) ∈ transvections R.s := by
  let M := R.pair h x
  rw [M.three_translations m i hz]
  refine R.moves_by_transvection h _ (M.mul (M.travel_mem _) (M.travel_mem _))
    (R.moves_by_transvection h _ (M.travel_mem _) (R.travel_transvection h x _)
      _ (M.travel_mem _) (R.travel_transvection h x _))
    _ (M.travel_mem _) (R.travel_transvection h x _)

theorem root_isotropy (t : ℝ) :
    ⇑(h.move (flow ((R.pair h x).rotationGen m i z) t)) ∈ connectedIsotropy R.s x := by
  let M := R.pair h x
  let A := M.rotationGen m i z
  let g : ℝ → X → X := fun r y => h.move (flow A r) y
  have u : A ∈ M.k := M.rotation_mem m i z
  have hc : Continuous g := continuous_pi fun y => (h.orbit_smooth u.1 y).continuous
  have hi : id ∈ Set.range g := ⟨0,funext (fun y => by simp [g,h.move_one])⟩
  apply (isPreconnected_range hc).subset_connectedComponentIn hi _
    (show _ ∈ Set.range g from ⟨t,rfl⟩)
  rintro _ ⟨s,rfl⟩
  exact ⟨_,R.root_transvection h m i hz s,R.fixes_point h (M.K_path u s),rfl⟩
end Reflections

end
end PolarHeat.Riemann
