/-
A mixed-line rotation annihilates the remaining short space.
-/
import PolarHeat.MixedLineOrient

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

lemma sum_zero (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : u ∈ M.rootSpace (X i+X j)) (hv : v ∈ M.rootSpace (X k)) :
    M.spin (X i+X j) u v = 0 := by
  have h := M.axis_string d.pos d.gap (d.size i) (d.size j) (d.ortho hij)
  refine M.spin_vanish h.left (d.nonzero k) hu hv (d.gap _ ?_) (d.gap _ ?_)
  · rw [norm_add_sq_real,inner_add_left,d.ortho hik,d.ortho hjk,d.plus_size hij,d.size]
    linarith [d.pos]
  rw [norm_sub_sq_real,inner_add_left,d.ortho hik,d.ortho hjk,d.plus_size hij,d.size]
  linarith [d.pos]

lemma minus_zero (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : u ∈ M.rootSpace (X i-X j)) (hv : v ∈ M.rootSpace (X k)) :
    M.spin (X i-X j) u v = 0 := by
  have h : X i-X j ≠ 0 := by
    intro he
    have ht := d.minus_size hij
    rw [he,norm_zero] at ht
    linarith [d.pos]
  refine M.spin_vanish h (d.nonzero k) hu hv (d.gap _ ?_) (d.gap _ ?_)
  · rw [norm_add_sq_real,inner_sub_left,d.ortho hik,d.ortho hjk,d.minus_size hij,d.size]
    linarith [d.pos]
  rw [norm_sub_sq_real,inner_sub_left,d.ortho hik,d.ortho hjk,d.minus_size hij,d.size]
  linarith [d.pos]

end ThreeAxes

end SymmetricPair
end
end PolarHeat
