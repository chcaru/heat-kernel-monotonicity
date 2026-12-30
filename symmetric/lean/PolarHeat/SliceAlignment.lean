/-
Align two sections at a common tangent vector or endpoint by the identity component of the stabilizer.
-/
import PolarHeat.EndpointSlice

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

variable [FiniteDimensional ℝ T] (h : M.Flat F)
include s h

theorem polar (hv : v ∈ s.space) :
    ∃ U ∈ s.group.carrier, M.action U v ∈ F := by
  obtain ⟨a,ha,he⟩ := M.regular h
  obtain ⟨U,hu,hc⟩ := s.group.align a v (fun W hw => s.bracket _ (s.stable W hw v hv)
    a (s.axis ha))
  exact ⟨U,hu,(he _).mp hc⟩

theorem linear_adjust (hu : U ∈ s.group.carrier) (ha : v ∈ F) (hb : w ∈ F)
    (he : M.action U w = v) :
    ∃ W ∈ (s.group.atVector v).carrier, W * U ∈ (s.group.normalizer F).carrier := by
  let r := s.restrict h ⟨v,ha⟩
  refine s.group.adjust h _ (fun _ h => (s.group.vector h).1) hu ?_
  intro W hw a h₁ b h₂ t
  have hi : M.action U b ∈ r.space := by
    refine ⟨s.stable _ hu _ (s.axis h₂),?_⟩
    have hh := (M.action_commute (s.group.subset hu)).mpr (h.abelian b h₂ w hb)
    rwa [he] at hh
  exact r.bracket _ (r.stable W hw _ hi) _ (r.axis h₁) t

omit s in
theorem endpoint_adjust (hu : U ∈ M.fullK.component.carrier) (a b : F)
    (he : U (M.point b) = M.point a) :
    ∃ W ∈ (M.fullK.component.atPoint (M.point a)).carrier,
      W * U ∈ (M.fullK.component.normalizer F).carrier := by
  let r := endpoint h a
  refine M.fullK.component.adjust h _ (fun _ h => (M.fullK.component.point h).1) hu ?_
  intro W hw v hv w hw' t
  have hi : M.action U w ∈ r.space := by
    have hu' := M.fullK.component.subset hu
    have hh := M.odd_transport hu' (M.travel_mem b)
      (M.travel_commute (h.abelian _ b.2 _ hw'))
    rw [M.same_symmetry (M.mul hu'.1 (M.travel_mem b)) (M.travel_mem a) he] at hh
    exact hh
  exact r.bracket _ (r.stable W hw _ hi) _ (r.axis hv) t
end Slice
end SymmetricPair
end
end PolarHeat
