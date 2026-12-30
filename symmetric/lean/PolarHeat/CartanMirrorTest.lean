/-
A scalar centralizer and a nonzero symmetry trace distinguish the actual reflection from its negative.
-/
import PolarHeat.CartanConjugationTest

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace System
variable (L : System T H) (R : System T G)
    {A B : Op H} {C D : Op G} {u v : T}

def Scalars := ∀ A : Op H, (∀ v, Commute A (L.P v)) → ∃ t : ℝ, A = t • (1 : Op H)

theorem relative (h : L.Match A B) (ha : A ∈ unitary (Op H)) (hb : B ∈ unitary (Op H))
    (x : T) : Commute (star B * A) (L.P x) := by
  have he := congrArg (fun C => star B * C * A) (h x)
  change star B * (A * L.P x * star A) * A = star B * (B * L.P x * star B) * A at he
  rw [mul_assoc,mul_assoc,ha.1,mul_one,← mul_assoc,← mul_assoc,← mul_assoc,hb.1,one_mul] at he
  exact he

lemma mirror_orthogonal (ha : A ∈ unitary (Op H)) : L.mirror A ∈ unitary (Op H) :=
  mul_mem (mul_mem ha L.orthogonal) (show star A ∈ unitary (Op H) from
    ⟨by rw [star_star];exact ha.2,by rw [star_star];exact ha.1⟩)

lemma mirror_trace (ha : A ∈ unitary (Op H)) :
    LinearMap.trace ℝ H (L.mirror A).toLinearMap = LinearMap.trace ℝ H L.S.toLinearMap := by
  change LinearMap.trace ℝ H (A.toLinearMap * L.S.toLinearMap * (star A).toLinearMap) = _
  have he : (star A).toLinearMap * A.toLinearMap = 1 := congrArg (fun Z : Op H => Z.toLinearMap) ha.1
  rw [LinearMap.trace_mul_cycle ℝ,he,one_mul]

end System

end CartanMatrix
end
end PolarHeat
