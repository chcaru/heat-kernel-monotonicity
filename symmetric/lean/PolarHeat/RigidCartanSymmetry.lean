/-
The adjoint test recovers the actual point symmetry for an asymmetric orthogonal splitting.
-/
import PolarHeat.CartanMirrorTest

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

structure Rigid : Prop where
  scalar : L.Scalars
  unequal : LinearMap.trace ℝ H L.S.toLinearMap ≠ 0

lemma recover (d : L.Rigid) (ha : A ∈ unitary (Op H)) (h : L.Match (L.mirror A) L.S) :
    L.mirror A = L.S := by
  obtain ⟨t,ht⟩ := d.scalar _ (L.relative h (L.mirror_orthogonal ha) L.orthogonal)
  have he : L.mirror A = t • L.S := by
    have hh := congrArg (L.S * ·) ht
    simpa only [← mul_assoc,L.orthogonal.2,one_mul,mul_smul_comm,mul_one] using hh
  have hc := L.mirror_trace ha
  rw [he,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul] at hc
  have ho : t = 1 := mul_right_cancel₀ d.unequal (by rw [hc,one_mul])
  rwa [ho,one_smul] at he

theorem mirror_iff {L : System T H} {R : System T G} (e : L.SameTriples R)
    (d : R.Rigid) (h : L.Paired R A C) :
    L.Match (L.mirror A) L.S ↔ R.mirror C = R.S := by
  rw [e.mirrors h]
  exact ⟨R.recover d h.right,fun he x => by rw [he]⟩

end System

end CartanMatrix
end
end PolarHeat
