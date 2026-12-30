/-
A spanning connected root system precludes any proper nonzero commuting summand.
-/
import PolarHeat.SummandRoot
import PolarHeat.SimultaneousAlignment
import PolarHeat.ConnectedBlock

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Submodule

variable {M} {D : Submodule ℝ T} (s : M.Summand D) [FiniteDimensional ℝ T]
include s

variable {F : Submodule ℝ T} (h : M.Flat F)

open Deck

theorem Summand.linked_side {i j : M.Root F} (hij : linked (M.roots h) i j) :
    ((M.roots h i).a:T) ∈ D ↔ ((M.roots h j).a:T) ∈ D := by
  induction hij with
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb
  | rel i j hn =>
    constructor
    · intro hi
      exact (s.normal_side h j).resolve_right fun hj => hn (hj _ hi)
    intro hj
    exact (s.normal_side h i).resolve_right fun hi => hn
      (by rw [real_inner_comm]; exact hi _ hj)

theorem Summand.spanning (hf : curved (M.roots h) = ⊤)
    (hi : ∀ i, ((M.roots h i).a:T) ∈ D) : D = ⊤ := by
  have hl : F ≤ D := by
    intro v hv
    have hh : curved (M.roots h) ≤ D.comap F.subtype :=
      span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hi i)
    exact hh (show (⟨v,hv⟩:F) ∈ curved (M.roots h) by rw [hf];trivial)
  apply orthogonal_eq_bot_iff.mp
  apply (Dᗮ.eq_bot_iff).mpr
  intro v hv
  obtain ⟨U,hu,he⟩ := M.align_summand h s.complement hv
  have hn : M.action U v = 0 :=
    inner_self_eq_zero.mp ((M.supported_mem hu hv) _ (hl he))
  exact norm_eq_zero.mp (by rw [← M.action_norm hu.1,hn,norm_zero])

theorem Summand.trivial (hc : RootConnected (M.roots h)) : D = ⊥ ∨ D = ⊤ := by
  obtain ⟨i⟩ := hc.some
  rcases s.normal_side h i with ha|ha
  · exact Or.inr (s.spanning h hc.full fun j => (s.linked_side h (hc.join i j)).mp ha)
  have he := s.complement.spanning h hc.full fun j =>
    (s.complement.linked_side h (hc.join i j)).mp ha
  left
  rw [← orthogonal_orthogonal D,he,top_orthogonal_eq_bot]

end SymmetricPair
end
end PolarHeat
