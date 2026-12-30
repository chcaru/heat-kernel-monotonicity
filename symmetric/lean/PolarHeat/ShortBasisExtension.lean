/-
Extending the first short basis by two exchanges with the base axis.
-/
import PolarHeat.AlignedShortBases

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

variable [FiniteDimensional ℝ T]

lemma extend :
    ∃ f : Fin 3 → Fin s → T, (∀ i a, f i a ∈ M.rootSpace (X i)) ∧
      (∀ i a b, r * ⟪f i a,f i b⟫ = if a = b then 1 else 0) ∧
      ∀ i, i ≠ 0 → ∃ u ∈ M.rootSpace (X i+X 0), ‖u‖^2*r = 2 ∧
        ∀ a, M.spin (X i+X 0) u (f 0 a) = f i a := by
  obtain ⟨b,hb,hb'⟩ := d.first_basis
  have ha (i : Fin 3) : ∃ u, i ≠ 0 → u ∈ M.rootSpace (X i+X 0) ∧ ‖u‖^2*r = 2 := by
    by_cases hi : i = 0
    · exact ⟨0,fun hn => (hn hi).elim⟩
    obtain ⟨u,hu,hn⟩ := M.of_length (by rw [d.plus hi];decide) d.pos 2 two_pos
    exact ⟨u,fun _ => ⟨hu,hn⟩⟩
  choose v hv using ha
  let f (i : Fin 3) (a : Fin s) := if i = 0 then b a else M.spin (X i+X 0) (v i) (b a)
  refine ⟨f,fun i a => ?_,fun i a c => ?_,fun i hi =>
    ⟨_,(hv i hi).1,(hv i hi).2,fun a => by simp [f,hi]⟩⟩
  · by_cases hi : i = 0
    · subst i;simpa [f] using hb a
    rw [show f i a = _ from if_neg hi]
    exact (d.sum hi (hv i hi).1 (hv i hi).2).right _ (hb a)
  by_cases hi : i = 0
  · subst i;simpa [f] using hb' a c
  simp only [f,if_neg hi,(d.sum hi (hv i hi).1 (hv i hi).2).symm.isometry (hb a) (hb c),hb']

end ThreeAxes

end SymmetricPair
end
end PolarHeat
