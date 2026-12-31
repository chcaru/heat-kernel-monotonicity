/-
An explicit orthogonal frame with six short directions and fifteen bivectors.
-/
import PolarHeat.SixOrthogonal
import PolarHeat.Frame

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

abbrev Slot := Fin 6 ⊕ {p : Fin 6 × Fin 6 // p.1 < p.2}

omit d in
lemma slot_count : Fintype.card Slot = 21 := by decide

abbrev vector (_d : M.RotationSeed f o b A) : Slot → T :=
  Sum.elim f (fun p => M.blade f o A p.1.1 p.1.2)

abbrev generator (_d : M.RotationSeed f o b A) : Slot → H →L[ℝ] H :=
  Sum.elim (M.wing f o A) (fun p => M.wheel f p.1.1 p.1.2)

lemma full_frame : Frame d.vector where
  pos p := by
    apply pow_pos
    apply norm_pos_iff.mpr
    cases p with
    | inl i => exact d.regular i
    | inr ij => exact d.blade_ne ij.2.ne
  ortho p q h := by
    rcases p with i|⟨⟨k,l⟩,g⟩ <;> rcases q with j|⟨⟨r,s⟩,e⟩
    · exact d.single_ortho (fun a => h (congrArg Sum.inl a))
    · exact d.pair_ortho e.ne
    · rw [real_inner_comm]; exact d.pair_ortho g.ne
    exact d.blade_ortho e g (fun a => h (congrArg Sum.inr (Subtype.ext a.symm)))

lemma gen_mem (p : Slot) : d.generator p ∈ M.k := by
  cases p with
  | inl i => exact d.wing_mem i
  | inr ij => exact M.bracket_mem _ _

end RotationSeed

end SymmetricPair
end
end PolarHeat
