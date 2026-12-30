/-
The orthogonal realization identifies the pointwise topology on isometries with the matrix topology.
-/
import PolarHeat.IsometryAction
import PolarHeat.CompactMatrices

open Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Representation.Full
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

variable (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X]
open Set
variable {Z : Type} {f : X → Z}

theorem inverse_representation :
    ∃ J : (X → X) → H →L[ℝ] H, (∀ e : X ≃ᵢ X, J e = h.rep e) ∧
      ContinuousOn J (range fun e : X ≃ᵢ X => (e : X → X)) := by
  letI : CompactSpace h.group := isCompact_iff_compactSpace.mp h.compact
  letI : Nonempty h.group := ⟨⟨1,h.one_mem⟩⟩
  let u : h.group → X → X := fun A => h.move A.val
  have hc : Continuous u := by
    apply continuous_pi
    intro y
    apply (h.smooth.continuous.isClosedEmbedding h.inj).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def,u,h.move_apply (Subtype.property _)]
    exact continuous_subtype_val.clm_apply continuous_const
  have hi : Function.Injective u := by
    intro A B he
    have he' : h.move A.val = h.move B.val := IsometryEquiv.ext (congrFun he)
    exact Subtype.ext (by rw [← h.rep_move A.2,he',h.rep_move B.2])
  let j := Function.invFun u
  have hj (e : X ≃ᵢ X) : j e = (⟨h.rep e,⟨e,rfl⟩⟩ : h.group) := by
    have he := Function.leftInverse_invFun hi (⟨h.rep e,⟨e,rfl⟩⟩ : h.group)
    simpa only [u,h.move_rep] using he
  refine ⟨fun e => (j e).val,fun e => congrArg Subtype.val (hj e),
    continuous_subtype_val.comp_continuousOn ?_⟩
  apply (hc.isClosedEmbedding hi).isEmbedding.continuousOn_iff.mpr
  apply continuousOn_id.congr
  rintro _ ⟨e,rfl⟩
  simp only [Function.comp_apply,hj,u,h.move_rep,id_eq]

end
end PolarHeat.Representation.Full
