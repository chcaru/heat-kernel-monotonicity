/-
The canonical odd generators compare directly with a second orthogonal representation.
-/
import PolarHeat.CartanEqualReflections
import PolarHeat.EndpointSymmetry
import PolarHeat.TripleCurvature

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

open CartanMatrix
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def system : CartanMatrix.System T H where
  P := M.P
  inj := M.inj
  skew v := M.skew (M.mem v)
  S := M.S
  square := M.involution
  orthogonal := ⟨(M.unitary M.symmetry).2,(M.unitary M.symmetry).1⟩
  odd := M.anti

variable {D : CartanMatrix.System T G} {C B' : Op G}

lemma same_triples (h : ∀ x y z, D.P (M.jac z x y) = ⁅⁅D.P x,D.P y⁆,D.P z⁆) :
    M.system.SameTriples D := fun x y z => ⟨_,(M.P_jac z x y).symm,(h x y z).symm⟩

lemma same_mirror (e : M.system.SameTriples D) (d : D.Rigid)
    (hu : U ∈ M.G) (hv : V ∈ M.G) (h : M.system.Paired D U C) (g : M.system.Paired D V B')
    (hx : U M.o = V M.o) :
    D.mirror C = D.mirror B' :=
  CartanMatrix.System.paired_equal e d h g (M.same_symmetry hu hv hx)

end SymmetricPair
end
end PolarHeat
