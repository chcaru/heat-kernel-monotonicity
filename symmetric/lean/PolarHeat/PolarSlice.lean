/-
The polar linear action and its restriction to a commuting direction.
-/
import PolarHeat.AdjustFlats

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

/-- A polar tangent space and the connected compact group rotating it.
Further centralizing a flat vector gives a smaller example. -/
structure Slice (F : Submodule ℝ T) (y : H) where
  group : M.Isotropy
  conn : IsPreconnected group.carrier
  fixes : ∀ U ∈ group.carrier, U y = y
  space : Submodule ℝ T
  axis : F ≤ space
  stable : ∀ U ∈ group.carrier, ∀ v ∈ space, M.action U v ∈ space
  bracket : ∀ v ∈ space, ∀ w ∈ space, ∀ t, flow ⁅M.P v,M.P w⁆ t ∈ group.carrier

variable {M}
namespace Slice
variable {F : Submodule ℝ T} {y : H} (s : M.Slice F y)

def pole (M : SymmetricPair T H) (F : Submodule ℝ T) : M.Slice F M.o where
  group := M.fullK.component
  conn := M.fullK.conn
  fixes _ hu := (M.fullK.component.subset hu).2
  space := ⊤
  axis := le_top
  stable _ _ _ _ := Submodule.mem_top
  bracket v _ w _ := M.fullK.path (M.K_path (M.bracket_mem v w))

def restrict (h : M.Flat F) (a : F) : M.Slice F y where
  group := s.group.atVector a
  conn := (s.group.stabilizer a).conn
  fixes _ hu := s.fixes _ (s.group.vector hu).1
  space := s.space ⊓ {
    carrier := {v | Commute (M.P v) (M.P a)}
    zero_mem' := by simp [Commute,SemiconjBy]
    add_mem' := by
      intro v w hv hw
      rw [mem_setOf_eq,map_add]
      exact Commute.add_left hv hw
    smul_mem' := by
      intro t v hv
      rw [mem_setOf_eq,map_smul]
      exact Commute.smul_left hv t }
  axis := fun a' ha' => ⟨s.axis ha',h.abelian _ ha' _ a.2⟩
  stable := by
    rintro U hu v ⟨hv,he⟩
    obtain ⟨hu,hf⟩ := s.group.vector hu
    refine ⟨s.stable _ hu _ hv,?_⟩
    have hi := (M.action_commute (s.group.subset hu) (v := v) (w := a)).mpr he
    rwa [hf] at hi
  bracket := by
    rintro v ⟨hv,he⟩ w ⟨hw,hf⟩
    apply s.group.vector_flow (M.bracket_mem _ _) _ (s.bracket v hv w hw)
    exact Commute.sub_left (Commute.mul_left he hf) (Commute.mul_left hf he)
end Slice
end SymmetricPair
end
end PolarHeat
