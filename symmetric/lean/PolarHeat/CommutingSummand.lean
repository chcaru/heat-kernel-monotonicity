/-
An orthogonal splitting whose opposite transvections commute.
-/
import PolarHeat.RelativeIsotropy

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

def Summand (D : Submodule ℝ T) : Prop :=
  ∀ a ∈ D, ∀ w ∈ Dᗮ, Commute (M.P a) (M.P w)

open Submodule

variable {M} {D : Submodule ℝ T} (s : M.Summand D) [FiniteDimensional ℝ T]
include s

theorem Summand.complement : M.Summand Dᗮ := by
  intro w hw a ha
  rw [orthogonal_orthogonal] at ha
  exact (s a ha w hw).symm

theorem Summand.residual (v : T) :
    Commute (M.P v) (M.P (v - D.starProjection v)) := by
  have h := s _ (D.starProjection_apply_mem v) _ (sub_starProjection_mem_orthogonal v)
  have hi := h.add_left (Commute.refl _)
  rw [← map_add,add_sub_cancel] at hi
  exact hi

omit s in
theorem orthogonal_invariant (hu : U ∈ M.K) (hf : ∀ w ∈ Dᗮ, M.action U w = w)
    (hv : v ∈ D) : M.action U v ∈ D := by
  have hl : M.action U v ∈ Dᗮᗮ := by
    intro w hw
    rw [← hf w hw,M.action_inner hu,real_inner_comm]
    exact hw v hv
  rwa [orthogonal_orthogonal] at hl

theorem Summand.relative {a b c : T} (he : M.point c = M.travel a (M.point b))
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hv : v ∈ D) :
    M.action (star (M.travel c) * (M.travel a * M.travel b)) v ∈ D :=
  orthogonal_invariant (M.relative_K he) (fun w hw =>
    M.relative_fix he (s a ha w hw) (s b hb w hw) (s c hc w hw)) hv

end SymmetricPair
end
end PolarHeat
