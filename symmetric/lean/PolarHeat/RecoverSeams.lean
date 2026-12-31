/-
Invert the sum and difference planes to recover every cross-block rotation.
-/
import PolarHeat.RotationSimple

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

lemma toral_single (k : ℕ) (i : Fin (n+1)) :
    toral n k (EuclideanSpace.single i (Real.sqrt 2)) = axis k i := by
  change diagonal _ _ = _
  rw [diagonal,sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma separate (S : Submodule ℝ (Alg ι)) (h : u + v ∈ S) (g : u + -v ∈ S) :
    u ∈ S ∧ v ∈ S := by
  have hu : u ∈ S := by
    have t : (2:ℝ) • u ∈ S := by
      rw [show (2:ℝ) • u = (u + v) + (u + -v) by rw [two_smul]; abel]
      exact S.add_mem h g
    simpa [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using S.smul_mem ((2:ℝ)⁻¹) t
  exact ⟨hu,by simpa using S.sub_mem h hu⟩

lemma recover (S : Submodule ℝ (Alg (Row n k))) (h : ∀ l t, planes l t ∈ S)
    (ij : i < j) (a b : Bool) : seam k i j a b ∈ S := by
  let p : Edges n := ⟨(i,j),ij⟩
  have v (t : Bool) : seam k i j t false ∈ S ∧ seam k i j (!t) true ∈ S := by
    apply separate
    · simpa only [planes,link,p,if_true] using h (.inr (p,t)) t
    simpa only [planes,link,p,Bool.not_eq_self,if_false] using h (.inr (p,!t)) t
  cases b
  · exact (v a).1
  simpa using (v (!a)).2

end
end PolarHeat.RotationGroup
