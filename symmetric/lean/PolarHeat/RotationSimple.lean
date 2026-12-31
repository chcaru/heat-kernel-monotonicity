/-
The two families of positive roots have no repeats, even modulo sign.
-/
import PolarHeat.RotationPositive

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

lemma simple (n k : ℕ) [Subsingleton (Fin k)] : Simple (factors n k) := by
  constructor
  · intro i
    exact (by norm_num : (0:ℝ) < 2)
  intro a b he
  obtain ⟨r,e⟩ := unsigned (a := a) (b := b) he
  have nz (j : Fin (n+1)) (s : Bool) :
      (if s then dualStep n j else -dualStep n j) ≠ 0 := by
    have h : dualStep n j ≠ 0 := by
      intro h
      simpa [h] using dual_pair j j
    split <;> simp [h]
  rcases a with p|⟨p,s⟩ <;> rcases b with q|⟨q,t⟩ <;>
    simp only [vector,first,direction] at r e
  · exact congrArg Sum.inl (Prod.ext r (Subsingleton.elim _ _))
  · rw [r,eq_comm,add_eq_left] at e
    exact (nz _ _ e).elim
  · rw [r,add_eq_left] at e
    exact (nz _ _ e).elim
  rw [r,add_right_inj] at e
  obtain ⟨h,g⟩ := second_eq e
  exact congrArg Sum.inr (Prod.ext (Subtype.ext (Prod.ext r h)) g)

end
end PolarHeat.RotationGroup
