/-
In dimension 21 these rotations define a linear correction of all transvections.
-/
import PolarHeat.BladeFrame
import PolarHeat.FrameDimension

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

variable (dim : finrank ℝ T = 21)
include dim

lemma full_span : space d.vector = ⊤ :=
  d.full_frame.independent.span_eq_top_of_card_eq_finrank (slot_count.trans dim.symm)

def basis (d : M.RotationSeed f o b A) (dim : finrank ℝ T = 21) : Basis Slot ℝ T :=
  Basis.mk d.full_frame.independent (d.full_span dim).ge

lemma basis_apply (p : Slot) : d.basis dim p = d.vector p := Basis.mk_apply _ _ _

variable [FiniteDimensional ℝ T]

def correction (d : M.RotationSeed f o b A) (dim : finrank ℝ T = 21) : T →L[ℝ] H →L[ℝ] H :=
  ((d.basis dim).constr ℝ d.generator).toContinuousLinearMap

lemma correction_eq (p : Slot) : d.correction dim (d.basis dim p) = d.generator p := by
  exact Basis.constr_basis (d.basis dim) ℝ d.generator p

lemma correction_mem (v : T) : d.correction dim v ∈ M.k := by
  rw [← (d.basis dim).sum_repr v,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,d.correction_eq]
  exact M.k.smul_mem _ (d.gen_mem i)

end RotationSeed

end SymmetricPair
end
end PolarHeat
