/-
Realize all root Jacobi fields with the same one-parameter family of isometries.
-/
import PolarHeat.RotationField
import PolarHeat.ConnectedRootFlow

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

theorem root_fields :
    ∃ g : ℝ → X ≃ᵢ X, IsometricFlow E g ∧
      (∀ t, g t x = x) ∧ (∀ t, ⇑(g t) ∈ connectedIsotropy R.s x) ∧
      ∀ v : F, RotationField E R.s x (fun s : ℝ => R.Exp h x (s • (v : TangentSpace 𝓘(ℝ,E) x)))
        v z ⟪(R.pair h x).weight m i,v⟫ g := by
  let M := R.pair h x
  let A := M.rotationGen m i z
  have u : A ∈ M.k := M.rotation_mem m i z
  refine ⟨_,smooth_group h u.1,fun t => R.fixes_point h (M.K_path u t),
    R.root_isotropy h m i hz,fun v => ⟨R.tangent_turn h m i hz v,?_⟩⟩
  let T := fun s : ℝ => R.shift h x (s • (v : TangentSpace 𝓘(ℝ,E) x))
  have hu : IsometricFlow E T := by
    have he : T = fun t => h.move (flow (M.P v) t) := by
      funext t
      exact congrArg h.move (M.travel_smul v t)
    rw [he]
    exact smooth_group h (M.mem v)
  refine ⟨T,hu,fun s => R.travel_transvection h x _,fun s => rfl,fun s => ?_⟩
  have ht := R.tangent_field h m i hz (s • v)
  dsimp only at ht
  rw [real_inner_smul_right] at ht
  exact ht
end Reflections

end
end PolarHeat.Riemann
