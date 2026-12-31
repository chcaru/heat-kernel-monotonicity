/-
The negative skew eigenspace of the real three-plane reflection consists exactly of the rectangular off-diagonal blocks.
-/
import PolarHeat.ConjugationTwist
import PolarHeat.GrassmannPole

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

theorem mirror (s : ℕ) : Twist.Mirror (pole s) :=
  ⟨by simpa [star_eq_conjTranspose] using pole_star s,pole_square s⟩

def blockMap (s : ℕ) : Tangent s →ₗ[ℝ] Full s where
  toFun := block
  map_add' := block_add
  map_smul' := block_smul

def odd (s : ℕ) := (blockMap s).range

theorem skewed (s : ℕ) : odd s ≤ skew (Index s) := by
  rintro _ ⟨X,rfl⟩
  change (block X)ᵀ = -block X
  simpa [star_eq_conjTranspose] using block_star X

lemma conjugate_block (X : Tangent s) :
    Twist.conjugate (pole s) (block X) = -block X := by
  rw [Twist.conjugate,pole_odd,Matrix.neg_mul,Matrix.mul_assoc,pole_square,Matrix.mul_one]

lemma block_of_odd (hs : Aᵀ = -A) (he : Twist.conjugate (pole s) A = -A) :
    A = block A.toBlocks₂₁ := by
  obtain ⟨P,B,C,Q,h⟩ : ∃ P B C Q, A = fromBlocks P B C Q :=
    ⟨_,_,_,_,(fromBlocks_toBlocks A).symm⟩
  subst A
  simp only [Twist.conjugate,pole,fromBlocks_multiply,fromBlocks_neg,fromBlocks_inj] at he
  simp at he
  simp [fromBlocks_transpose,fromBlocks_neg] at hs
  simp [block]
  refine ⟨?_,by rw [hs.2.1,neg_neg],?_⟩
  · ext i j
    have hu := congrFun (congrFun he.1 i) j
    simp only [Matrix.neg_apply] at hu
    simpa using (show P i j = 0 by linarith)
  ext i j
  have hu := congrFun (congrFun he.2 i) j
  simp only [Matrix.neg_apply] at hu
  simpa using (show Q i j = 0 by linarith)

end
end PolarHeat.ThreePlane
