/-
Point reflection preserves the connected stabilizers used to compare frames.
-/
import PolarHeat.OrbitParameters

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

theorem central_symmetry (x : T) : M.point (-x) = M.S (M.point x) := by
  have hk : M.S ∈ M.K := ⟨M.symmetry,M.fix⟩
  have he : M.action M.S x = -x := by
    apply M.inj
    rw [M.P_action hk,M.anti,neg_mul,mul_assoc,(M.unitary M.symmetry).1,mul_one,map_neg]
  rw [← he,M.point_action hk]

theorem flipped_stab (G : M.Isotropy) (x : H) :
    (G.atPoint x).carrier ⊆ (G.atPoint (M.S x)).carrier := by
  apply (G.fixing x).conn.subset_connectedComponentIn (G.atPoint x).one
  intro W hw
  obtain ⟨hu,he⟩ := G.point hw
  have hk := G.subset hu
  refine ⟨hu,?_⟩
  rw [← mul_apply_eq_comp,(M.natural hk.1 hk.2).eq,mul_apply_eq_comp,he]
end SymmetricPair
end
end PolarHeat
