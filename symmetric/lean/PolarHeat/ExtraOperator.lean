/-
The flat symmetry intertwines the radial Laplacian and transports all invariant eigenfunctions.
-/
import PolarHeat.ExtraSymmetry
import PolarHeat.MatchedOperator
import PolarHeat.SmoothFlat
import PolarHeat.OrbitEigenfunctions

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

theorem operator (p : CentralForm R L) (hn : Natural R n)
    (hf : ContDiff ℝ 2 f) (hx : Free R x) :
    radialOp R (f ∘ T) x = radialOp R f (T x) := by
  have hd := hf.differentiable (by norm_num)
  unfold radialOp
  congr 1
  · simp only [pull_hessian T hf]
    exact trace_invariant (fderiv ℝ (fderiv ℝ f) (T x))
      ((stdOrthonormalBasis ℝ V).map T) (stdOrthonormalBasis ℝ V)
  let v := (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f (T x))
  have hv (w : V) : fderiv ℝ f (T x) w = ⟪w,v⟫ :=
    ((real_inner_comm ..).trans InnerProductSpace.toDual_symm_apply).symm
  have he (w : V) : fderiv ℝ (f ∘ T) x w = ⟪w,T.symm v⟫ := by
    rw [pull_gradient T hd,hv,T.inner_map_eq_flip]
  have ht := h.drift_eq p hn hx (T.symm v)
  rw [T.apply_symm_apply] at ht
  simp only [he,hv]
  exact ht

theorem eigen (p : CentralForm R L) (hn : Natural R n) (hf : RadialEigen R L t f) :
    RadialEigen R L t (f ∘ T) := by
  refine ⟨hf.smooth.comp T.contDiff,?_,?_,fun x hx => ?_⟩
  · intro x z hz
    rw [Function.comp_apply,map_sub,hf.periodic _ _ ((h.periods z).mp hz)]
    rfl
  · intro g x
    let A : group R := ⟨_,(h.normalizes _).mp g.property⟩
    have he : A.val (T x) = T (g.val x) := by
      change T (g.val (T.symm (T x))) = _
      rw [T.symm_apply_apply]
    rw [Function.comp_apply,← he,hf.invariant]
    rfl
  rw [h.operator p hn hf.smooth hx,hf.equation _ (h.free p hn hx)]
  rfl

end Extra
end
end PolarHeat.Harmonic
