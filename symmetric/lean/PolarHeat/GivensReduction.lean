/-
Successively eliminate all nonpivot entries while fixing a prescribed set of coordinate vectors.
-/
import PolarHeat.WordVectorIsometry

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : CartanMatrix.System T (EuclideanSpace ℝ ι)}
    (g : ∀ {p q : ι}, p ≠ q → ∀ t, D.Word (givens p q t))
    {p : ι} {x : EuclideanSpace ℝ ι} {K : Set ι}
include g

theorem reduce_on (hp : p ∉ K) (hx : ∀ i ∈ K, x i = 0) (s : Finset ι) :
    ∃ A, D.Word A ∧ (∀ i ∈ K, A (unit i) = unit i) ∧
      ∀ j ∈ s, j ≠ p → A x j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,.one,fun _ _ => rfl,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨A,ha,hf,he⟩ := ih
    have hh : ∀ i ∈ K, A x i = 0 := by
      intro i hi
      rw [← unit_inner,← hf i hi,preserve_inner ha.mem,unit_inner,hx _ hi]
    by_cases e : j = p ∨ j ∈ K
    · refine ⟨_,ha,hf,?_⟩
      intro k hk hg
      rcases Finset.mem_insert.mp hk with rfl|h
      · exact hh _ (e.resolve_left hg)
      exact he k h hg
    obtain ⟨h,hj'⟩ := not_or.mp e
    obtain ⟨t,ht⟩ := eliminate (A x) (Ne.symm h)
    refine ⟨_,(g (Ne.symm h) t).mul ha,fun i hi => ?_,fun k hk hg => ?_⟩
    · rw [mul_apply_eq_comp,hf i hi,givens_fix (ne_of_mem_of_not_mem hi hp)
        (ne_of_mem_of_not_mem hi hj')]
    rw [mul_apply_eq_comp]
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact ht
    rw [givens_other _ hg (ne_of_mem_of_not_mem hk hj),he k hk hg]

end ThreePlane
end
end PolarHeat
