/-
The six short directions have equal positive squared length and distinct vectors are orthogonal.
-/
import PolarHeat.ShortSixFrame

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

lemma short_dot (i j : Fin 3) (t p : Fin 2) :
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

lemma length (i : Fin 3) (t : Fin 2) : ‖f i t‖^2 * r = 1 := by
  rw [mul_comm,← real_inner_self_eq_norm_sq,d.dot,if_pos rfl]

lemma norm_ne (i : Fin 3) (t : Fin 2) : ‖f i t‖ ≠ 0 := by
  intro e
  have h := d.length i t
  rw [e] at h
  norm_num at h

end ShortSix

end SymmetricPair
end
end PolarHeat
