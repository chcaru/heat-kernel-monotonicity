/-
The last nonzero entry is a sign. A spare direction corrects the sign without disturbing earlier columns.
-/
import PolarHeat.GivensReduction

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

lemma reduce_unit (hp : p ∉ K) (hx : ∀ i ∈ K, x i = 0) (hn : ‖x‖ = 1) :
    ∃ A, D.Word A ∧ (∀ i ∈ K, A (unit i) = unit i) ∧ (A x = unit p ∨ A x = -unit p) := by
  obtain ⟨A,ha,hf,he⟩ := reduce_on g hp hx Finset.univ
  have hw : A x = (A x p) • unit p := by
    ext i
    by_cases h : i = p
    · subst i;simp [unit_apply]
    simp [unit_apply,h,he i (Finset.mem_univ _) h]
  have ht := preserve_norm ha.mem x
  rw [hn,hw,norm_smul,unit_norm,mul_one,Real.norm_eq_abs] at ht
  refine ⟨_,ha,hf,?_⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ht with h|h
  · left;rw [hw,h,one_smul]
  right;rw [hw,h,neg_smul,one_smul]

theorem fix_column (hp : p ∉ K) (hx : ∀ i ∈ K, x i = 0) (hn : ‖x‖ = 1)
    {j : ι} (hj : j ∉ K) (h : p ≠ j) :
    ∃ A, D.Word A ∧ (∀ i ∈ K, A (unit i) = unit i) ∧ A x = unit p := by
  obtain ⟨A,ha,hf,hx'|hx'⟩ := reduce_unit g hp hx hn
  · exact ⟨_,ha,hf,hx'⟩
  refine ⟨_,(g h Real.pi).mul ha,fun i hi => ?_,?_⟩
  · rw [mul_apply_eq_comp,hf i hi,givens_fix (ne_of_mem_of_not_mem hi hp)
        (ne_of_mem_of_not_mem hi hj)]
  rw [mul_apply_eq_comp,hx',map_neg,givens_first h,Real.cos_pi,Real.sin_pi,
    zero_smul,add_zero,neg_smul,one_smul,neg_neg]

end ThreePlane
end
end PolarHeat
