/-
Intrinsic coweights and coroots for all signed types, including the nonreduced case.
-/
import PolarHeat.SignedDuality
import PolarHeat.CoweightLattice

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open Harmonic.Alcove

lemma Family.cube_in (h : Family r s l m f R) (p : Simple R) : cube f ≤ coweights R := by
  suffices ∀ k, integerOn (cube f) (R k).a by
    intro v hv k
    rw [real_inner_comm]
    exact this k v hv
  apply (h.check p (test_upper _)).mpr
  refine ⟨fun _ i => on_cube.mpr ?_,fun _ i => on_cube.mpr ?_,fun i j _ => ?_⟩
  · intro j
    exact ⟨if i = j then 1 else 0,by simp [h.dual]⟩
  · intro j
    exact ⟨if i = j then 2 else 0,by simp [real_inner_smul_left,h.dual]⟩
  constructor <;> apply on_cube.mpr <;> intro k
  · exact ⟨(if i = k then 1 else 0)-(if j = k then 1 else 0),by
      rw [rescale,smul_sub,inner_sub_left];change ⟪rescale r (f i),_⟫ - ⟪rescale r (f j),_⟫ = _;simp [h.dual]⟩
  exact ⟨(if i = k then 1 else 0)+(if j = k then 1 else 0),by
      rw [rescale,smul_add,inner_add_left];change ⟪rescale r (f i),_⟫ + ⟪rescale r (f j),_⟫ = _;simp [h.dual]⟩

theorem Family.lattices (h : Family r s l m f R) (p : Dynkin.Arrangement R) :
    corootSpan R = base f l ∧ coweights R = if 0 < s then cube f else half f := by
  have u := central p
  have a := h.model u
  refine ⟨h.lattice u.toSimple,?_⟩
  split
  next hs => exact le_antisymm (a.single hs) (h.cube_in u.toSimple)
  next hs =>
    refine le_antisymm a.hi (sup_le (h.cube_in u.toSimple)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
    change halfSum f ∈ coweights R
    suffices ∀ k, integerOn (Submodule.span ℤ {halfSum f}) (R k).a by
      intro k
      rw [real_inner_comm]
      exact this k _ (Submodule.subset_span rfl)
    have test {x : V} {j : ℤ} (he : ⟪x,halfSum f⟫ = j) :
        integerOn (Submodule.span ℤ {halfSum f}) x := by
      refine fun _ hz => TypeA.integral_span ?_ hz
      rintro _ rfl
      exact ⟨j,he⟩
    apply (h.check u.toSimple (test_upper _)).mpr
    have ht (i) : ⟪rescale r (f i),halfSum f⟫ = 1/2 := h.at_halfSum i
    refine ⟨fun he => (hs he).elim,fun _ i => test (j := 1) ?_,fun i j _ =>
      ⟨test (j := 0) ?_,test (j := 1) ?_⟩⟩
    · rw [real_inner_smul_left,ht];norm_num
    · rw [rescale,smul_sub,inner_sub_left];change ⟪rescale r (f i),_⟫ - ⟪rescale r (f j),_⟫ = _
      rw [ht,ht];norm_num
    · rw [rescale,smul_add,inner_add_left];change ⟪rescale r (f i),_⟫ + ⟪rescale r (f j),_⟫ = _
      rw [ht,ht];norm_num

end
end PolarHeat.ClassicalType
