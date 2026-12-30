/-
When the mixed and short multiplicities agree, the mixed component maps back to the entire short space.
-/
import PolarHeat.RootBracketProject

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
include r h

theorem return_sum [FiniteDimensional ℝ T] (hv : v ∈ M.rootSpace b) (hn : ‖v‖ = 1)
    (he : finrank ℝ (M.rootSpace a) = finrank ℝ (M.rootSpace (a-b)))
    (hy : y ∈ M.rootSpace (a-b)) :
    M.spin b v (M.spin b v y - M.spin (a-b) y v) = -⟪b,a⟫ • y := by
  let d := M.spin b v y - M.spin (a-b) y v
  have hd : d ∈ M.rootSpace a := r.sum_mem hv hy
  have hu : M.spin b v d ∈ M.rootSpace (a-b) := by
    rw [← M.spin_swap r.left r.right hd hv r.absent]
    exact r.into hd hv
  let z := M.spin b v d + ⟪b,a⟫ • y
  have hz : z ∈ M.rootSpace (a-b) :=
    (M.rootSpace _).add_mem hu ((M.rootSpace _).smul_mem _ hy)
  obtain ⟨w,hw,hw'⟩ := r.onto h hv (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) he hz
  have ht := r.spin_inner h hd hw hv
  rw [hw',hn,one_pow,mul_one] at ht
  have hp : ⟪d,w⟫ = -2*⟪y,z⟫ := by rw [← hw'];exact r.sum_pair hw hv hy
  have h0 : z = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by
    conv_lhs => lhs; unfold z
    rw [inner_add_left,real_inner_smul_left]
    rw [hp] at ht
    linarith)
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h0

end StringStep
end SymmetricPair
end
end PolarHeat
