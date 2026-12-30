/-
Agreement of intrinsic and standard matrix triple products on the elementary basis.
-/
import PolarHeat.RealMatrixCoordinates

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow CartanMatrix ThreePlane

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

variable (ht : finrank ℝ T = (3+s)*3)

lemma elementary_triples (p q l : Row s) (i j k : Fin 3) :
    (ThreePlane.system (d.coordinates ht)).P (M.jac (d.entry l k) (d.entry p i) (d.entry q j)) =
      ⁅⁅(ThreePlane.system (d.coordinates ht)).P (d.entry p i),
        (ThreePlane.system (d.coordinates ht)).P (d.entry q j)⁆,
        (ThreePlane.system (d.coordinates ht)).P (d.entry l k)⁆ := by
  rw [d.triple,d.horizontal_image,d.horizontal_image,d.horizontal_image,
    ← oper_bracket,← oper_bracket,matrix_triple]
  simp only [map_add,map_sub,apply_ite ((ThreePlane.system (d.coordinates ht)).P),
    apply_ite (oper (Index s)),map_zero,d.horizontal_image]

end ShortBasis

end SymmetricPair
end
end PolarHeat
