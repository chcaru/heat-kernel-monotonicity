/-
Canonical lower lattice of each signed family, including the
nonreduced case and the common rank-two realization.
-/
import PolarHeat.SignedSupport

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


namespace Family
variable (d : Family r s l m f R)
include d

lemma middle_minus (h : i ≠ j) :
    corootOf (rescale r (f i - f j)) = f i - f j := by
  apply dual_middle d.positive
  rw [norm_sub_sq_real,d.size,d.size,d.hf.ortho i j h]; ring

lemma middle_plus (h : i ≠ j) :
    corootOf (rescale r (f i + f j)) = f i + f j := by
  apply dual_middle d.positive
  rw [norm_add_sq_real,d.size,d.size,d.hf.ortho i j h]; ring

lemma another (i : Fin (n+1)) : ∃ j, i ≠ j := by
  have hx := d.rank
  let k : Fin (n+1) := ⟨1,by omega⟩
  by_cases h : i = 0
  · exact ⟨k, by simp [h,k]⟩
  exact ⟨0,h⟩

lemma span_iff (hs : Simple R) :
    corootSpan R ≤ H ↔ even f ≤ H ∧ (0 < l → cube f ≤ H) := by
  rw [coroot_le,d.check hs (test_span H)]
  constructor
  · rintro ⟨-,hl,hp⟩
    have he (i j) (h : i ≠ j) : f i - f j ∈ H ∧ f i + f j ∈ H := by
      simpa only [d.middle_minus h,d.middle_plus h] using hp i j h
    constructor
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,j,rfl⟩
      by_cases e : i = j
      · subst j
        obtain ⟨j,hj⟩ := d.another i
        convert! H.add_mem (he _ _ hj).1 (he _ _ hj).2 using 1
        abel
      exact (he i j e).2
    intro ht
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simpa only [dual_double d.positive (d.size _)] using! hl ht i
  rintro ⟨he,hl⟩
  refine ⟨fun _ i => ?_,fun h i => ?_,fun i j h => ?_⟩
  · simp only [dual_short d.positive (d.size _)]
    exact he (double_mem _ _)
  · simp only [dual_double d.positive (d.size _)]
    exact hl h (unit_mem _ _)
  simp only [d.middle_minus h,d.middle_plus h]
  exact ⟨he (diff_mem _ _ _),he (sum_mem _ _ _)⟩

theorem lattice (hs : Simple R) : corootSpan R = base f l := by
  have hh := (d.span_iff hs).mp (le_refl _)
  refine le_antisymm ((d.span_iff hs).mpr ?_) ?_
  · unfold base
    split
    · exact ⟨even_le _,fun _ => le_rfl⟩
    next he => exact ⟨le_rfl,fun hx => (he hx).elim⟩
  unfold base
  split
  next h => exact hh.2 h
  exact hh.1

end Family
end
end PolarHeat.ClassicalType
