/-
Spare directions and skew symmetry test orthogonality of the tangent pairs.
-/
import PolarHeat.TangentPairs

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

omit d in
lemma spare (i j k l : Fin 6) : ∃ a, a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l := by
  have h : ({i,j,k,l} : Finset (Fin 6)).card < Finset.univ.card (α := Fin 6) := by
    rw [Finset.card_univ,Fintype.card_fin]
    have a := Finset.card_insert_le i {j,k,l}
    have c := Finset.card_insert_le j {k,l}
    have e := Finset.card_insert_le k {l}
    rw [Finset.card_singleton] at e
    omega
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨a,by simpa using ha⟩

omit d in
lemma wheel_ortho {f : Fin 6 → T} {a i : Fin 6} (h : M.ad (M.wheel f a i) v = 0)
    (g : M.ad (M.wheel f a i) w = z) : ⟪v,z⟫ = 0 := by
  have e := M.ad_skew (M.bracket_mem (f a) (f i)) v w
  rw [h,g,inner_zero_left,add_zero] at e
  exact e

lemma single_ortho (h : i ≠ j) : ⟪f i,f j⟫ = 0 := by
  obtain ⟨_,a,b',_⟩ := spare i j j j
  exact wheel_ortho (d.away a h.symm) (d.fst b')

lemma pair_ortho_aux (h : i ≠ j) (g : i ≠ k) : ⟪f k,M.blade f o A i j⟫ = 0 := by
  obtain ⟨_,a,b',c,_⟩ := spare i j k k
  exact wheel_ortho (d.away c g) (d.blade_first a b' h)

end RotationSeed

end SymmetricPair
end
end PolarHeat
