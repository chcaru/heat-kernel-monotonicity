/-
Orthogonality including pairs sharing one direction.
-/
import PolarHeat.SixSpare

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

namespace RotationSeed
variable {M} {f : Fin 6 → T} {o b i j k l : Fin 6} (d : M.RotationSeed f o b A)
include d

lemma pair_ortho (h : i ≠ j) : ⟪f k,M.blade f o A i j⟫ = 0 := by
  by_cases g : i = k
  · subst k
    rw [blade,d.alternating,inner_neg_right,d.pair_ortho_aux h.symm h.symm,neg_zero]
  exact d.pair_ortho_aux h g

lemma blade_ortho_aux (h : i ≠ j) (g : i ≠ k) (e : i ≠ l) :
    ⟪M.blade f o A k l,M.blade f o A i j⟫ = 0 := by
  obtain ⟨_,a,b',c,m⟩ := spare i j k l
  exact wheel_ortho (d.blade_away c g m e) (d.blade_first a b' h)

lemma blade_ortho (h : i < j) (g : k < l) (e : (i,j) ≠ (k,l)) :
    ⟪M.blade f o A k l,M.blade f o A i j⟫ = 0 := by
  have m : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l) := by
    simp only [ne_eq,Prod.mk.injEq] at e ⊢
    omega
  rcases m with p|p
  · exact d.blade_ortho_aux h.ne p.1 p.2
  rw [blade,blade,d.alternating i j,inner_neg_right,d.blade_ortho_aux h.ne' p.1 p.2,neg_zero]

end RotationSeed

end SymmetricPair
end
end PolarHeat
