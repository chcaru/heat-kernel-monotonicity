/-
A short-root basis with compatible choices of all three mixed rotations.
-/
import PolarHeat.ThreeAxisTransfer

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

structure ShortBasis (X : Fin 3 → F) (r : ℝ) (s : ℕ)
    (f : Fin 3 → Fin s → T) : Prop extends M.ThreeAxes X r s where
  mem : ∀ i a, f i a ∈ M.rootSpace (X i)
  dot : ∀ i a b, r * ⟪f i a,f i b⟫ = if a = b then 1 else 0
  carry : ∀ {i j}, i ≠ j → ∃ u ∈ M.rootSpace (X i+X j), ‖u‖^2*r = 2 ∧
    ∀ a, M.spin (X i+X j) u (f j a) = f i a

namespace ThreeAxes
variable {M} (d : M.ThreeAxes X r s) [FiniteDimensional ℝ T]
include d

lemma first_basis :
    ∃ f : Fin s → T, (∀ a, f a ∈ M.rootSpace (X 0)) ∧
      ∀ a b, r * ⟪f a,f b⟫ = if a = b then 1 else 0 := by
  let W := M.rootSpace (X 0)
  let e : Fin s ≃ Fin (finrank ℝ W) := finCongr (d.short 0).symm
  let B := stdOrthonormalBasis ℝ W
  have hr := d.pos
  refine ⟨fun a => Real.sqrt r⁻¹ • (B (e a) : T),fun a => W.smul_mem _ (B _).property,?_⟩
  intro a b
  have he : ⟪(B (e a) : T),(B (e b) : T)⟫ = if a = b then 1 else 0 := by
    split_ifs with h
    · subst b
      rw [real_inner_self_eq_norm_sq,show ‖(B (e a) : T)‖ = 1 from B.orthonormal.1 _,one_pow]
    exact B.orthonormal.inner_eq_zero (e.injective.ne h)
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc (Real.sqrt r⁻¹),← sq,
    Real.sq_sqrt (by positivity),he]
  field_simp

end ThreeAxes

end SymmetricPair
end
end PolarHeat
