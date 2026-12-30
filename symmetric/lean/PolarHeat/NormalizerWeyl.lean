/-
Induction on polar slices bounds the action of the connected normalizer by the restricted Weyl group.
-/
import PolarHeat.WeylSubgroup
import PolarHeat.NormalizerInduction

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

lemma other_normalizers :
    IsCompact ((s.group.normalizer F).carrier \ (s.weylPart h).carrier) := by
  change IsCompact {U ∈ (s.group.normalizer F).carrier | U ∉ (s.weylPart h).carrier}
  refine s.group.compact_predicate h _ ?_
  rintro U hu V hv he hn ⟨_,hw⟩
  have ha : s.group.onFlat hu = s.group.onFlat hv :=
    LinearIsometryEquiv.ext fun x => Subtype.ext (he x)
  exact hn ⟨hu,ha.symm ▸ hw⟩

theorem weyl_normalizer (hu : U ∈ (s.group.normalizer F).carrier) :
    s.group.onFlat hu ∈ Harmonic.group (M.roots h) := by
  suffices hi : ∀ n : ℕ, ∀ z : M.Slice F M.o, finrank ℝ z.space = n →
      (z.group.normalizer F).carrier ⊆ (z.weylPart h).carrier by
    obtain ⟨_,hk⟩ := hi _ s rfl hu
    exact hk
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz
    rcases le_or_gt (finrank ℝ z.crossSection) 1 with hd|hd
    · exact fun _ hw => ⟨hw,z.rank_one_weyl h hd hw⟩
    apply z.normalizer_induction h hd _ (z.other_normalizers h)
    intro v hv hn W hw
    have hl := (z.restrict_lt h v hv hn).trans_eq hz
    obtain ⟨_,hk⟩ := ih _ hl _ rfl hw
    let he : W ∈ (z.group.normalizer F).carrier := ⟨(z.group.vector hw.1).1,hw.2⟩
    refine ⟨he,?_⟩
    have hh : z.group.onFlat he = (z.restrict h v).group.onFlat hw :=
      LinearIsometryEquiv.ext fun _ => rfl
    rw [hh]
    exact hk

end Slice
end SymmetricPair
end
end PolarHeat
