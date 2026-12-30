/-
Two axis signs for the interaction of a short and a long root.
-/
import PolarHeat.ShortPairExchange
import PolarHeat.RootStringAxis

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

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ThreeAxes
variable {M} (d : M.ThreeAxes X r s)
include d

lemma swap_positive (ha : ‖a‖^2 = 2*r) (hi : ⟪X i,a⟫ = r)
    (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace (X i)) :
    M.spin (X i) v u = M.spin a u v := by
  have ne : a ≠ 0 := by intro e;rw [e,norm_zero] at ha;linarith [d.pos]
  apply M.spin_swap (d.nonzero _) ne hv hu
  apply d.gap
  rw [norm_add_sq_real,d.size,ha,hi]
  linarith [d.pos]

lemma swap_negative (ha : ‖a‖^2 = 2*r) (hi : ⟪X i,a⟫ = -r)
    (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace (X i)) :
    M.spin (X i) v u = -M.spin a u v := by
  rw [← M.spin_flip]
  apply d.swap_positive _ _ _ hv
  · rwa [norm_neg]
  · rw [inner_neg_right,hi,neg_neg]
  rwa [M.root_neg]

end ThreeAxes

end SymmetricPair
end
end PolarHeat
