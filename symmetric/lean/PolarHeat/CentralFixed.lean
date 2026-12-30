/-
A connected polar group fixes every central tangent vector by finiteness of its orbit on the flat.
-/
import PolarHeat.FiniteNormalizer
import PolarHeat.SliceAlignment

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

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

theorem fixed (hv : v ∈ F) (hc : ∀ U ∈ s.group.carrier, M.action U v ∈ F)
    (hu : U ∈ s.group.carrier) : M.action U v = v := by
  let Z := (fun W => M.action W v) '' s.group.carrier
  have hz : IsPreconnected Z := s.conn.image _ (M.continuous_action v).continuousOn
  have hf : Z.Finite := by
    apply ((s.group.finite_action h).image (fun f => f ⟨v,hv⟩)).subset
    rintro _ ⟨W,hw,rfl⟩
    obtain ⟨A,ha,hn⟩ := s.linear_adjust h hw (hc W hw) hv rfl
    refine ⟨_,⟨A*W,hn,rfl⟩,?_⟩
    change M.action (A*W) v = M.action W v
    rw [s.group.act_mul (s.group.vector ha).1 hw]
    exact (s.group.vector ha).2
  haveI := isPreconnected_iff_preconnectedSpace.mp hz
  haveI : DiscreteTopology Z := hf.isDiscrete.to_subtype
  have ht : (Set.univ : Set Z).Subsingleton := isPreconnected_univ.subsingleton
  exact congrArg Subtype.val (ht (mem_univ (⟨_,U,hu,rfl⟩ : Z))
    (mem_univ (⟨v,1,s.group.one,M.action_one v⟩ : Z)))

theorem central_fixed (hv : v ∈ F) (hc : ∀ w ∈ s.space, Commute (M.P v) (M.P w))
    (hu : U ∈ s.group.carrier) : M.action U v = v := by
  refine s.fixed h hv (fun U hu => h.central _ (fun w hw => ?_)) hu
  have he := (M.action_commute (s.group.subset hu)).mpr
    (hc _ (s.stable _ (s.group.inv hu) _ (s.axis hw)))
  rwa [s.group.redo hu] at he
end Slice
end SymmetricPair
end
end PolarHeat
