/-
Rank at most one in the moving flat forces a coroot shift, even in the nonreduced case.
-/
import PolarHeat.ReflectionDisplacement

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

theorem rank_one (hd : finrank ℝ s.crossSection ≤ 1)
    (hu : U ∈ (s.group.normalizer F).carrier) (x : F) (he : M.point x = y) :
    s.group.onFlat hu x - x ∈ corootSpan (M.roots h) := by
  let z := s.group.onFlat hu x
  by_cases hz : z = x
  · change z - x ∈ _
    rw [hz,sub_self]
    exact Submodule.zero_mem _
  have hn : ¬ ∀ w ∈ s.space, Commute (M.P x) (M.P w) :=
    fun he => hz (Subtype.ext (s.central_fixed h x.2 he hu.1))
  push Not at hn
  obtain ⟨w,hw,hc⟩ := hn
  haveI := M.root_finite h
  letI := Fintype.ofFinite (M.Root F)
  obtain ⟨i,hi,n,hen⟩ := s.singular_root h x he hw hc
  let a := (M.roots h i).a
  have ha : (a:T) ≠ 0 := fun e => M.roots_ne h i (Subtype.ext e)
  have hm : (↑(z-x):T) ∈ s.crossSection := by
    refine ⟨(z-x).property,(Submodule.mem_orthogonal _ _).mpr fun b hb => ?_⟩
    have hi := M.action_inner (s.group.subset hu.1) b x
    rw [hb.2 U hu.1] at hi
    change ⟪b,M.action U x - (x:T)⟫ = 0
    rw [inner_sub_right,hi,sub_self]
  obtain ⟨t,ht⟩ := proportional hd hi ha hm
  have hp : z-x = t • a := Subtype.ext ht
  rw [inline_diff (M.roots_ne h i) hp hz ((s.group.onFlat hu).norm_map x) hen]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
end Slice
end SymmetricPair
end
end PolarHeat
