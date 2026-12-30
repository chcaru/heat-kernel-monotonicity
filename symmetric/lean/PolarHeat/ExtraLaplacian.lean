/-
Symmetry of the smoothly extended polar operator across all wall intersections.
-/
import PolarHeat.ExtraOperator
import PolarHeat.SmoothPolarOperator
import PolarHeat.OpenFlats

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {T : V ≃ₗᵢ[ℝ] V} {f : V → ℝ}

namespace Extra
variable [FiniteDimensional ℝ V] (h : Extra R L n T)
include h

omit [FiniteDimensional ℝ V] in
lemma smooth (hf : SmoothFlat R L f) : SmoothFlat R L (f ∘ T) := by
  refine ⟨hf.smooth.comp T.contDiff,?_,?_⟩
  · intro x z hz
    rw [Function.comp_apply,map_sub,hf.periodic _ _ ((h.periods z).mp hz)]
    rfl
  intro g x
  let A : group R := ⟨_,(h.normalizes _).mp g.property⟩
  have he : A.val (T x) = T (g.val x) := by
    change T (g.val (T.symm (T x))) = _
    rw [T.symm_apply_apply]
  rw [Function.comp_apply,← he,hf.invariant]
  rfl

theorem commute (p : CentralForm R L) (hn : Natural R n) (hf : SmoothFlat R L f) :
    regularOp R (f ∘ T) = regularOp R f ∘ T := by
  have hg := h.smooth hf
  apply Continuous.ext_on (free_dense p) (hg.op_smooth p).continuous
    ((hf.op_smooth p).continuous.comp T.continuous)
  intro x hx
  rw [Function.comp_apply,regularOp_eq hg.smooth hx,regularOp_eq hf.smooth (h.free p hn hx)]
  exact h.operator p hn (hf.smooth.of_le (by decide)) hx

end Extra
end
end PolarHeat.Harmonic
