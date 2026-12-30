/-
The full tangent triple products agree with the standard real Grassmannian representation.
-/
import PolarHeat.BasisTripleComparison
import PolarHeat.RealTripleComparison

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

theorem grassmann_triples : M.system.SameTriples (ThreePlane.system (d.coordinates ht)) := by
  apply M.triples_of_basis (d.basis ht)
  rintro ⟨p,i⟩ ⟨q,j⟩ ⟨l,k⟩
  simp only [d.basis_apply]
  exact d.elementary_triples ht p q l i j k

end ShortBasis

end SymmetricPair
end
end PolarHeat
