/-
In a rank-one moving section a nontrivial normalizer element is a restricted-root reflection.
-/
import PolarHeat.SingleDisplacement
import PolarHeat.RankOneSlice
import PolarHeat.FlatNormalizer

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient Harmonic

namespace Slice
variable {F : Submodule ℝ T} {y : H} (s : M.Slice F M.o)

variable [FiniteDimensional ℝ T] (h : M.Flat F)
include s h

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

lemma moving_period (hu : U ∈ (s.group.normalizer F).carrier)
    (hn : s.group.onFlat hu ≠ 1) :
    ∃ x : F, M.point x = M.o ∧ s.group.onFlat hu x ≠ x := by
  by_contra! he
  apply hn
  let B := Module.finBasis ℤ (M.periods h)
  let b := B.ofZLatticeBasis ℝ (M.periods h)
  have hc (i) : b i ∈ M.periods h := by
    rw [show b i = (B i).val from B.ofZLatticeBasis_apply _ _ _]
    exact (B i).property
  have ht : (s.group.onFlat hu).toLinearEquiv.toLinearMap = LinearMap.id :=
    b.ext fun i => he _ ((M.period_iff h _).mp (hc i))
  exact LinearIsometryEquiv.ext (fun v => LinearMap.congr_fun ht v)

theorem rank_one_weyl (hd : finrank ℝ s.crossSection ≤ 1)
    (hu : U ∈ (s.group.normalizer F).carrier) :
    s.group.onFlat hu ∈ Harmonic.group (M.roots h) := by
  by_cases hh : s.group.onFlat hu = 1
  · exact hh.symm ▸ (Harmonic.group (M.roots h)).one_mem
  obtain ⟨x,he,hx⟩ := s.moving_period h hu hh
  have hn : ¬ ∀ w ∈ s.space, Commute (M.P x) (M.P w) :=
    fun ha => hx (Subtype.ext (s.central_fixed h x.2 ha hu.1))
  push Not at hn
  obtain ⟨w,hw,hc⟩ := hn
  haveI := M.root_finite h
  letI := Fintype.ofFinite (M.Root F)
  obtain ⟨i,hi,_⟩ := s.singular_root h x he hw hc
  have ha : ((M.roots h i).a:T) ≠ 0 := fun e => M.roots_ne h i (Subtype.ext e)
  suffices hm : s.group.onFlat hu = reflect (M.roots h i).a by
    rw [hm]
    exact (Harmonic.generator (M.roots h) i).property
  refine (reflection_or_id (M.roots_ne h i) ?_).resolve_right hh
  intro a
  have hm : (↑(s.group.onFlat hu a - a):T) ∈ s.crossSection := by
    refine ⟨(_-a : F).property,(Submodule.mem_orthogonal _ _).mpr fun b hb => ?_⟩
    have h' := M.action_inner (s.group.subset hu.1) b a
    rw [hb.2 U hu.1] at h'
    change ⟪b,M.action U a - (a:T)⟫ = 0
    rw [inner_sub_right,h',sub_self]
  obtain ⟨t,ht⟩ := proportional hd hi ha hm
  exact ⟨t,Subtype.ext ht⟩

end Slice
end SymmetricPair
end
end PolarHeat
