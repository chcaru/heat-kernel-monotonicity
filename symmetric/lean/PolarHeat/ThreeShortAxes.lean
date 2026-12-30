/-
The root-space data for the real rank-three case, in Lie algebra scale.
-/
import PolarHeat.IntrinsicBChoices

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

structure ThreeAxes (X : Fin 3 → F) (r : ℝ) (s : ℕ) : Prop where
  flat : M.Flat F
  pos : 0 < r
  size : ∀ i, ‖X i‖^2 = r
  ortho : ∀ {i j}, i ≠ j → ⟪X i,X j⟫ = 0
  active : 0 < s
  short : ∀ i, finrank ℝ (M.rootSpace (X i)) = s
  plus : ∀ {i j}, i ≠ j → finrank ℝ (M.rootSpace (X i+X j)) = 1
  minus : ∀ {i j}, i ≠ j → finrank ℝ (M.rootSpace (X i-X j)) = 1
  gap : ∀ v : F, 2*r < ‖v‖^2 → M.Missing v

namespace ThreeAxes
variable {M} (d : M.ThreeAxes X r s)
include d

lemma nonzero (i) : X i ≠ 0 := by
  intro he
  have h := d.size i
  rw [he,norm_zero] at h
  linarith [d.pos]

lemma twice (i) : M.Missing (X i + X i) := by
  apply d.gap
  rw [norm_add_sq_real,real_inner_self_eq_norm_sq,d.size]
  linarith [d.pos]

lemma plus_size (hij : i ≠ j) : ‖X i+X j‖^2 = 2*r := by
  rw [norm_add_sq_real,d.ortho hij,d.size,d.size];ring

lemma minus_size (hij : i ≠ j) : ‖X i-X j‖^2 = 2*r := by
  rw [norm_sub_sq_real,d.ortho hij,d.size,d.size];ring

end ThreeAxes

end SymmetricPair
end
end PolarHeat
