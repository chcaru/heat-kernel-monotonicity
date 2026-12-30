/-
Closed sign sets for a compact family of representatives. No continuous section is required.
-/
import PolarHeat.OrientedConnectedSign

open Filter Set
open scoped Topology

namespace PolarHeat.CartanMatrix
noncomputable section

variable {Z W Y : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
    [TopologicalSpace W] [CompactSpace W] [TopologicalSpace Y] [T2Space Y]
    {p : W → Y} {q : Z → Y} {f : Z → W → ℝ}

omit [PreconnectedSpace Z] in
lemma closed_fibre (hp : Continuous p) (hq : Continuous q) (hf : Continuous (Function.uncurry f))
    (t : ℝ) : IsClosed {z | ∃ w, p w = q z ∧ f z w = t} := by
  have he : IsClosed {a : Z × W | p a.2 = q a.1 ∧ f a.1 a.2 = t} :=
    (isClosed_eq (hp.comp continuous_snd) (hq.comp continuous_fst)).inter
      (isClosed_eq hf continuous_const)
  convert isClosedMap_fst_of_compactSpace _ he using 1
  ext z
  constructor
  · rintro ⟨w,h,g⟩
    exact ⟨(z,w),⟨h,g⟩,rfl⟩
  rintro ⟨⟨x,w⟩,⟨h,g⟩,rfl⟩
  exact ⟨w,h,g⟩

end
end PolarHeat.CartanMatrix
