/-
Scaled orthonormal bases in all three short planes of a double frame.
-/
import PolarHeat.DoubleAxes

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

structure ShortSix (X : Fin 3 → F) (r : ℝ) (f : Fin 3 → Fin 2 → T) : Prop
    extends M.DoubleAxes X r where
  mem : ∀ i a, f i a ∈ M.rootSpace (X i)
  dot : ∀ i a b, r * ⟪f i a,f i b⟫ = if a = b then 1 else 0

namespace DoubleAxes
variable {M} (d : M.DoubleAxes X r) [FiniteDimensional ℝ T]
include d

lemma plane_basis (j : Fin 3) :
    ∃ f : Fin 2 → T, (∀ a, f a ∈ M.rootSpace (X j)) ∧
      ∀ a b, r * ⟪f a,f b⟫ = if a = b then 1 else 0 := by
  let W := M.rootSpace (X j)
  let e : Fin 2 ≃ Fin (finrank ℝ W) := finCongr (d.short j).symm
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

theorem short_six : ∃ f, M.ShortSix X r f := by
  choose f hf hg using d.plane_basis
  exact ⟨_,d,hf,hg⟩

end DoubleAxes

end SymmetricPair
end
end PolarHeat
