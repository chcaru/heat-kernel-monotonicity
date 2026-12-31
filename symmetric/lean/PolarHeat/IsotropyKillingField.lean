/-
The infinitesimal change of the initial tangent and the exact sine field along the exponential.
-/
import PolarHeat.IsotropyDifferential
import PolarHeat.IntrinsicJacobi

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

theorem tangent_turn (v : F) :
    let M := R.pair h x
    let A := M.rotationGen m i z
    HasDerivAt (fun t => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (h.move (flow A t)) x v :
      TangentSpace 𝓘(ℝ,E) x)) (⟪M.weight m i,v⟫ • z) 0 := by
  intro M A
  have hu := M.rotation_mem m i z
  have he := M.d_action hu (v : TangentSpace 𝓘(ℝ,E) x)
  rw [M.generator_action m i hz] at he
  exact he.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t =>
    R.isotropy_differential h (M.K_path hu t) v))

theorem tangent_field (v : F) :
    let M := R.pair h x
    let A := M.rotationGen m i z
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => h.move (flow A t) (R.Exp h x v)) 0 1 =
      sin ⟪M.weight m i,v⟫ • mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (R.shift h x v) x z := by
  intro M A
  apply h.D_inj (R.Exp h x v)
  refine (h.orbit_velocity (M.rotation_mem m i z).1 (R.Exp h x v)).trans ?_
  have ht := h.D_equivariant (isometry_smooth (R.shift h x v)) x z
  rw [R.shift_rep,← R.P_action h] at ht
  refine Eq.trans ?_ ((D (E := E) (b := b) (R.shift h x v x)).map_smul _ _).symm
  rw [← ht,R.Exp_image h]
  exact M.generator_endpoint m i hz v
end Reflections

end
end PolarHeat.Riemann
