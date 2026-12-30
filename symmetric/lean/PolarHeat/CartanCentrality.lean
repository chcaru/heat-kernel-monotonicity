/-
The reflection at a point has the pole action exactly when all the original tangent generators are odd there.
-/
import PolarHeat.IntrinsicCartanSystem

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

def CentralAt (U : Op H) := ∀ x, conj U M.S * M.P x = -(M.P x * conj U M.S)

lemma mirror_unitary (hu : U ∈ M.G) : conj U M.S ∈ _root_.unitary (Op H) :=
  M.system.mirror_orthogonal ⟨(M.unitary hu).2,(M.unitary hu).1⟩

lemma central_iff (hu : U ∈ M.G) :
    M.system.Match (M.system.mirror U) M.S ↔ M.CentralAt U := by
  refine forall_congr' fun x => ?_
  change conj U M.S * M.P x * star (conj U M.S) = M.S * M.P x * star M.S ↔ _
  rw [M.anti,neg_mul,mul_assoc (M.P x),(M.unitary M.symmetry).1,mul_one]
  constructor
  · intro h
    have he := congrArg (fun A => A * conj U M.S) h
    change _ * star (conj U M.S) * conj U M.S = -M.P x * conj U M.S at he
    rw [mul_assoc,(M.mirror_unitary hu).1,mul_one,neg_mul] at he
    exact he
  intro h
  rw [h,neg_mul,mul_assoc,(M.mirror_unitary hu).2,mul_one]

theorem central_mirror {D : CartanMatrix.System T G} {C : Op G}
    (e : M.system.SameTriples D) (d : D.Rigid)
    (hu : U ∈ M.G) (h : M.system.Paired D U C) : M.CentralAt U ↔ D.mirror C = D.S := by
  rw [← M.central_iff hu]
  exact CartanMatrix.System.mirror_iff e d h

end SymmetricPair
end
end PolarHeat
