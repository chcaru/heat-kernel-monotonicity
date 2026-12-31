/-
Eliminate zero normals in the reflection factorization. Pair successive factors using the sign of the determinant.
-/
import PolarHeat.RotationPaths

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

abbrev word (l : List (Normal ι)) : Rigid ι := (l.map (fun v => mirror v.val)).prod

omit [DecidableEq ι] in
lemma has_word (R : Rigid ι) : ∃ l : List (Normal ι), R = word l := by
  obtain ⟨l,-,rfl⟩ := R.reflections_generate_dim
  change ∃ m, (l.map mirror).prod = word m
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons v l ih =>
    obtain ⟨m,hm⟩ := ih
    rw [List.map_cons,List.prod_cons,hm]
    by_cases h : v = 0
    · subst v;rw [mirror_zero,one_mul];exact ⟨m,rfl⟩
    exact ⟨⟨v,h⟩::m,rfl⟩

lemma word_pair (v w : Normal ι) (l : List (Normal ι)) :
    matrix (word (v::w::l)) = (pair v w).val * matrix (word l) := by
  change matrix (mirror v.val * (mirror w.val * word l)) = _
  rw [← mul_assoc,mat_mul]
  rfl

lemma joins_word (h : 1 < Fintype.card ι) (l : List (Normal ι))
    (hd : (matrix (word l)).det = 1) :
    ∃ x : SO ι, x.val = matrix (word l) ∧ _root_.Joined 1 x := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨1,mat_one.symm,_root_.Joined.refl _⟩
  | singleton v =>
    simp only [word,List.map_singleton,List.prod_singleton,mirror_det v.property] at hd
    norm_num at hd
  | cons_cons v w l ih _ =>
    rw [word_pair,det_mul,(mem_specialOrthogonalGroup_iff.mp (pair v w).property).2,one_mul] at hd
    obtain ⟨x,hx,hj⟩ := ih hd
    refine ⟨pair v w * x,?_,?_⟩
    · rw [word_pair,← hx];rfl
    simpa using (pair_joined h v w).mul hj

end
end PolarHeat.RotationGroup
