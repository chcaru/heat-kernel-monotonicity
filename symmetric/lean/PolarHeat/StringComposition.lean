/-
Composition across index pairs is a Lie bracket up to sign.
-/
import PolarHeat.MixedTriangleString

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

namespace StringStep
variable {M} (q : M.StringStep a b)
include q

lemma compose (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b) (w : T) :
    M.spin (a-b) (M.spin a u v) w =
      M.spin b v (M.spin a u w) - M.spin a u (M.spin b v w) := by
  have ht := M.ad_bracket (M.gen_mem a u) (M.gen_mem b v) w
  suffices M.spin (a-b) (M.spin a u v) w = -M.ad ⁅M.gen a u,M.gen b v⁆ w by
    rw [this,ht,neg_sub];rfl
  apply M.inj
  rw [M.P_spin,map_neg,M.P_ad (M.k_bracket (M.gen_mem ..) (M.gen_mem ..)),
    M.gen_transition q.left q.right hu hv q.absent q.next,
    M.gen_pair q.left q.right hu hv q.absent,Bracket.neg_left]

end StringStep

end SymmetricPair
end
end PolarHeat
