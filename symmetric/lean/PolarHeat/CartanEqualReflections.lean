/-
Compare two points by translating the second point back to the origin.
-/
import PolarHeat.RigidCartanSymmetry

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

lemma mirror_equal (hb : B ∈ unitary (Op H)) :
    L.mirror A = L.mirror B ↔ L.mirror (star B * A) = L.S := by
  rw [L.mirror_mul,star_star]
  constructor
  · intro h
    rw [h,mirror,← mul_assoc,← mul_assoc,hb.1,one_mul,mul_assoc,hb.1,mul_one]
  intro h
  have he := congrArg (fun Z => B * Z * star B) h
  simp only [← mul_assoc,hb.2,one_mul] at he
  rw [mul_assoc,hb.2,mul_one] at he
  exact he

variable {L R}

theorem paired_equal (e : L.SameTriples R) (d : R.Rigid)
    (h : L.Paired R A C) (g : L.Paired R B D) (hx : L.mirror A = L.mirror B) :
    R.mirror C = R.mirror D := by
  rw [R.mirror_equal g.right,← mirror_iff e d (g.inv.mul h),(L.mirror_equal g.left).mp hx]
  exact fun _ => rfl

end System

end CartanMatrix
end
end PolarHeat
