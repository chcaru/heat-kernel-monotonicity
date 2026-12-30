/-
Induction on the slice dimension proves the coroot displacement theorem.
-/
import PolarHeat.NormalizerShifts
import PolarHeat.NormalizerInduction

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

/-- A connected polar slice fixing y moves each flat logarithm of y
only by a sum of coroots. The group need not be the full stabilizer. -/
theorem coroot_shift (hu : U ∈ (s.group.normalizer F).carrier)
    (x : F) (he : M.point x = y) :
    s.group.onFlat hu x - x ∈ corootSpan (M.roots h) := by
  let Q := corootSpan (M.roots h)
  suffices hi : ∀ n : ℕ, ∀ z : M.Slice F y, finrank ℝ z.space = n →
      (z.group.normalizer F).carrier ⊆ (z.shortShifts h Q).carrier from
    (hi _ s rfl hu).2 x he (s.group.onFlat hu x) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz
    rcases le_or_gt (finrank ℝ z.crossSection) 1 with hd | hd
    · intro W hw
      refine ⟨hw,?_⟩
      intro a ha b hb
      have hb' : z.group.onFlat hw a = b := Subtype.ext hb
      rw [← hb']
      exact z.rank_one h hd hw a ha
    apply z.normalizer_induction h hd _ (z.other_shifts h Q)
    intro v hv hn W hw
    have hl := (z.restrict_lt h v hv hn).trans_eq hz
    exact ⟨⟨(z.group.vector hw.1).1,hw.2⟩,(ih _ hl _ rfl hw).2⟩
end Slice
end SymmetricPair
end
end PolarHeat
