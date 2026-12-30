/-
Orientation cannot flip during a connected deformation of a pair with coincident mirrors.
-/
import PolarHeat.OrientedMatrixAction

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace System
variable (L : System T H) (R : System T G)
    {A B : Op H} {C D : Op G} {u v : T}

namespace Orientation
variable {L} (o : L.Orientation) {J K : Op H}

theorem connected {Z : Type} [TopologicalSpace Z] {s : Set Z} (hs : IsPreconnected s)
    {z w : Z} (hz : z ∈ s) (hw : w ∈ s) {p q : Z → Op H}
    (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (hu : ∀ x ∈ s, p x ∈ unitary (Op H)) (hv : ∀ x ∈ s, q x ∈ unitary (Op H))
    (he : ∀ x ∈ s, L.mirror (p x) = L.mirror (q x))
    (h : o.Same (p z) (q z)) : o.Same (p w) (q w) := by
  let f (x : Z) := o.sign (star (p x) * q x)
  have hf : ContinuousOn f s := o.continuous.comp_continuousOn (hp.star.mul hq)
  have ha (x) (hx : x ∈ s) : f x = 1 ∨ f x = -1 := o.signs (hu x hx) (hv x hx) (he x hx)
  refine ⟨hu w hw,hv w hw,he w hw,(ha w hw).resolve_right fun hn => ?_⟩
  have hg : f z = 1 := h.positive
  obtain ⟨u,h₁,h₂⟩ := hs.intermediate_value hw hz hf (show 0 ∈ Set.Icc (f w) (f z) by
    rw [hn,hg];constructor <;> norm_num)
  rcases ha u h₁ with h'|h' <;> linarith

end Orientation

end System

end CartanMatrix
end
end PolarHeat
