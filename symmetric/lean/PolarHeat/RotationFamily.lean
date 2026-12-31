/-
The actual multiplicity measure is the signed family with short mass twice the number of spare axes.
-/
import PolarHeat.EdgeCount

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

lemma weight_rows (n k : ℕ) :
    Rows (factors n k) (dualStep n) (2 * k) 0 2 := by
  intro g hg
  have hs (i j : Fin (n+1)) :
      PDE.pair g (dualStep n i) (dualStep n j) = PDE.pair g (dualStep n j) (dualStep n i) := by
    rw [PDE.pair,PDE.pair,← neg_sub (dualStep n j),hg,add_comm (dualStep n i)]
  rw [mass,Fintype.sum_sum_type,zero_mul,add_zero,div_self (by norm_num : (2:ℝ) ≠ 0),
    one_mul, ← count_edges _ hs, Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [factors,vector]
    ring
  rw [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp [factors,vector,direction,PDE.pair,sub_eq_add_neg]
  ring

theorem family (k : ℕ) (hn : 3 ≤ n) :
    Family (turnLength^2) (2 * k) 0 2 (steps n) (factors n k) :=
  ⟨steps_chart n,⟨by omega,by omega,by omega⟩,by positivity,le_rfl,by norm_num,weight_rows n k⟩

end
end PolarHeat.RotationGroup
