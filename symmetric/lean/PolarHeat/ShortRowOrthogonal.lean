/-
Orthogonality between columns and between short and axis rows.
-/
import PolarHeat.CoreToShort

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

lemma short_dot (i j : Fin 3) (t p : Fin s) :
    r * ⟪f i t,f j p⟫ = if t = p ∧ i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j;simp [d.dot]
  have e : freq (X i) ≠ freq (X j) := by
    intro he
    have ht := congrFun he (X i,X i)
    simp only [freq,real_inner_self_eq_norm_sq,d.size,d.ortho (Ne.symm h),zero_mul] at ht
    exact (mul_pos d.pos d.pos).ne' ht
  have ht : ⟪f i t,f j p⟫ = 0 :=
    M.orthogonal d.flat e ⟨_,d.mem i t⟩ ⟨_,d.mem j p⟩
  simp [ht,h]

lemma mixed_dot [FiniteDimensional ℝ T] (i j k : Fin 3) (t : Fin s) :
    ⟪d.core k i,f j t⟫ = 0 := by
  obtain ⟨l,hl⟩ := exists_ne k
  have h := M.spin_skew (X l) (f l t) (d.core k i) (d.core l j)
  rwa [d.spin_core,d.spin_core,if_pos rfl,if_neg hl,inner_zero_left,add_zero] at h

end ShortBasis

end SymmetricPair
end
end PolarHeat
