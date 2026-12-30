/-
Independent orthogonal generators have a nontrivial commutator on the adjacent root space.
-/
import PolarHeat.TwoStepString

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
variable {M} (r : M.StringStep a b) (h : M.Flat F)
include r

theorem reverse (he : ⟪a-b,a⟫ ≠ 0) : M.StringStep a (a-b) where
  left := r.left
  right := r.next
  next := by rw [sub_sub_cancel];exact r.right
  absent := r.beyond
  beyond := by rw [sub_sub_cancel];exact r.absent
  twice := r.twice
  angle := he

include h

theorem nonzero (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b) (hn : u ≠ 0) (hz : v ≠ 0) :
    M.spin a u v ≠ 0 := by
  intro he
  have hk := r.clifford h hu hu hv
  rw [he,map_zero,zero_add] at hk
  exact (smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (inner_self_ne_zero.mpr hn) r.angle)) hz)
    hk.symm

theorem rotate (he : ⟪a-b,a⟫ ≠ 0) (hu : u ∈ M.rootSpace a) (hw : w ∈ M.rootSpace a)
    (hv : v ∈ M.rootSpace b) (hn : u ≠ 0) (hk : w ≠ 0) (hz : v ≠ 0) (ho : ⟪u,w⟫ = 0) :
    M.ad ⁅M.gen a u,M.gen a w⁆ v ≠ 0 := by
  have hu' := (r.reverse he).nonzero h hu (r.into hw hv) hn (r.nonzero h hw hv hk hz)
  have hh := r.clifford h hu hw hv
  rw [ho,zero_mul,neg_zero,zero_smul] at hh
  rw [M.ad_bracket (M.gen_mem ..) (M.gen_mem ..)]
  change M.spin a u (M.spin a w v) - M.spin a w (M.spin a u v) ≠ 0
  rw [eq_neg_of_add_eq_zero_right hh,sub_neg_eq_add,← two_smul ℝ]
  exact smul_ne_zero two_ne_zero hu'

end StringStep
end SymmetricPair
end
end PolarHeat
