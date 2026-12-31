/-
Two long-root components recover the curvature on the six short-root vectors.
-/
import PolarHeat.LongSpinExtraction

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

namespace ShortSix
variable {M} {f : Fin 3 → Fin 2 → T} (d : M.ShortSix X r f)
include d

lemma plus_dot (h : i ≠ j) : ⟪X i+X j,X i⟫ = r := by
  rw [inner_add_left,real_inner_self_eq_norm_sq,d.size,d.ortho h.symm,add_zero]

lemma minus_dot (h : i ≠ j) : ⟪X i-X j,X i⟫ = r := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq,d.size,d.ortho h.symm,sub_zero]

lemma jac_pair (h : i ≠ j) (hu : u ∈ M.rootSpace (X i)) (hv : v ∈ M.rootSpace (X j))
    (hz : z ∈ M.rootSpace (X i)) :
    M.jac z (rescaled (X i)) (M.spin (X i) u v) =
      M.spin (X i) z (M.spin (X i) u v) := by
  have a := d.long_short (d.toDoubleAxes.plus_size h) (d.plus_dot h)
    (M.sum_root (d.toDoubleAxes.nonzero _) (d.toDoubleAxes.nonzero _) hu hv) hz
  have b := d.long_short (d.toDoubleAxes.minus_size h) (d.minus_dot h)
    (M.diff_root (d.toDoubleAxes.nonzero _) (d.toDoubleAxes.nonzero _) hu hv) hz
  rw [map_sub,map_sub] at a
  rw [map_add,map_add] at b
  apply smul_right_injective T (two_ne_zero (α := ℝ))
  dsimp only
  linear_combination (norm := module) a + b

lemma jac_third (h : i ≠ j) (g : i ≠ k) (e : j ≠ k)
    (hu : u ∈ M.rootSpace (X i)) (hv : v ∈ M.rootSpace (X j)) (hz : z ∈ M.rootSpace (X k)) :
    M.jac z (rescaled (X i)) (M.spin (X i) u v) = 0 := by
  have a := d.long_third (d.toDoubleAxes.plus_size h) (d.plus_dot h)
    (by rw [inner_add_left,d.ortho g,d.ortho e,add_zero])
    (M.sum_root (d.toDoubleAxes.nonzero _) (d.toDoubleAxes.nonzero _) hu hv) hz
  have b := d.long_third (d.toDoubleAxes.minus_size h) (d.minus_dot h)
    (by rw [inner_sub_left,d.ortho g,d.ortho e,sub_zero])
    (M.diff_root (d.toDoubleAxes.nonzero _) (d.toDoubleAxes.nonzero _) hu hv) hz
  rw [map_sub] at a
  rw [map_add] at b
  apply smul_right_injective T (two_ne_zero (α := ℝ))
  dsimp only
  linear_combination (norm := module) a + b

end ShortSix

end SymmetricPair
end
end PolarHeat
