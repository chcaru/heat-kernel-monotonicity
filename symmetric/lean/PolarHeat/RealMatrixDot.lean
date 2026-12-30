/-
All matrix entries are orthogonal with the same angular scale.
-/
import PolarHeat.ShortRowOrthogonal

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

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

variable [FiniteDimensional ℝ T]

lemma core_dot (p q i j : Fin 3) :
    r * ⟪d.core p i,d.core q j⟫ = if p = q ∧ i = j then 1 else 0 := by
  have h := M.spin_skew (X p) (f p d.slot) (f i d.slot) (d.core q j)
  rw [d.spin_core,d.spin_short,if_pos rfl,inner_neg_left] at h
  by_cases e : p = q
  · rw [if_pos e] at h
    rw [show ⟪d.core p i,d.core q j⟫ = ⟪f i d.slot,f j d.slot⟫ by linarith,d.short_dot]
    simp [e]
  rw [if_neg e,inner_zero_right] at h
  rw [show ⟪d.core p i,d.core q j⟫ = 0 by linarith,mul_zero,if_neg (by simp [e])]

lemma entry_dot (p q : Fin 3 ⊕ Fin s) (i j : Fin 3) :
    r * ⟪d.entry p i,d.entry q j⟫ = if p = q ∧ i = j then 1 else 0 := by
  cases p <;> cases q <;> simp [entry,d.core_dot,d.short_dot,d.mixed_dot]
  right;rw [real_inner_comm,d.mixed_dot]

end ShortBasis

end SymmetricPair
end
end PolarHeat
