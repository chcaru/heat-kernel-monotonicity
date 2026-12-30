/-
Remove the fixed directions and rotate the remaining sphere to the section.
-/
import PolarHeat.CentralFixed

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M}
namespace Slice
variable {F : Submodule ℝ T} {y : H} (s : M.Slice F y)

def fixedSpace : Submodule ℝ T where
  carrier := {v | v ∈ s.space ∧ ∀ U ∈ s.group.carrier, M.action U v = v}
  zero_mem' := ⟨s.space.zero_mem,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro a b ⟨ha,hf⟩ ⟨hb,hg⟩
    exact ⟨s.space.add_mem ha hb,fun U hu => by rw [map_add,hf U hu,hg U hu]⟩
  smul_mem' := by
    rintro t a ⟨ha,hf⟩
    exact ⟨s.space.smul_mem _ ha,fun U hu => by rw [map_smul,hf U hu]⟩

def moving : Submodule ℝ T := s.space ⊓ s.fixedSpaceᗮ
def crossSection : Submodule ℝ T := F ⊓ s.fixedSpaceᗮ

lemma cross_le : s.crossSection ≤ s.moving := inf_le_inf_right _ s.axis

lemma moved_orthogonal (hu : U ∈ s.group.carrier) (hv : v ∈ s.fixedSpaceᗮ) :
    M.action U v ∈ s.fixedSpaceᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  have he := M.action_inner (s.group.subset hu) z v
  rw [hz.2 U hu] at he
  exact he.trans ((Submodule.mem_orthogonal _ _).mp hv z hz)

lemma moved (hu : U ∈ s.group.carrier) (hv : v ∈ s.moving) :
    M.action U v ∈ s.moving :=
  ⟨s.stable _ hu _ hv.1,s.moved_orthogonal hu hv.2⟩

variable [FiniteDimensional ℝ T] (h : M.Flat F)

include h in
theorem fixed_le : s.fixedSpace ≤ F := by
  intro v hv
  obtain ⟨U,hu,he⟩ := s.polar h hv.1
  rwa [hv.2 U hu] at he

include h in
theorem rotate_into (hv : v ∈ s.moving) :
    ∃ U ∈ s.group.carrier, M.action U v ∈ s.crossSection := by
  obtain ⟨U,hu,he⟩ := s.polar h hv.1
  exact ⟨_,hu,he,s.moved_orthogonal hu hv.2⟩
end Slice
end SymmetricPair
end
end PolarHeat
