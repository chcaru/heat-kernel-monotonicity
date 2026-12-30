/-
Full span and nonsplitting at coroot periods force connected roots.
-/
import PolarHeat.CorootProjection
import PolarHeat.TangentBlock
import PolarHeat.ConnectedBlock
import PolarHeat.OrbitSplitting

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

open Riemann Deck Submodule
variable [Nontrivial X]
include q

theorem root_exists (hc : curved (M.roots h) = ⊤) : Nonempty (M.Root F) := by
  by_contra hn
  haveI : IsEmpty (M.Root F) := not_nonempty_iff.mp hn
  have he : curved (M.roots h) = ⊥ := by simp [curved]
  obtain ⟨y,hy⟩ := exists_ne q.o
  obtain ⟨v,hv,-⟩ := q.shortest y
  obtain ⟨U,hu,ha⟩ := M.polar h v
  have hz : (⟨M.action U v,ha⟩:F) ∈ curved (M.roots h) := by rw [hc];trivial
  rw [he,Submodule.mem_bot] at hz
  have ht : M.action U v = 0 := congrArg Subtype.val hz
  have hv' : v = 0 := norm_eq_zero.mp (by rw [← M.action_norm hu,ht,norm_zero])
  exact hy (by rw [← hv,hv',q.zero])

theorem connected_of_nonsplit (hc : curved (M.roots h) = ⊤)
    (he : M.periods h = corootSpan (M.roots h)) (hn : ¬ Splits X) :
    RootConnected (M.roots h) := by
  refine ⟨q.root_exists h hc,hc,fun i j => ?_⟩
  by_contra hj
  have hp := coroot_projection (R := M.roots h) i
  rw [← he] at hp
  refine hn (q.splits h (M.block_partition h i) hp ?_ ?_)
  · intro ht
    have hm := (linked.refl (M.roots h) i).mem
    rw [ht,Submodule.mem_bot] at hm
    exact M.roots_ne h i hm
  exact fun ht => hj (M.block_linked h (by rw [ht];trivial))

end Orbit
end SymmetricPair
end
end PolarHeat
