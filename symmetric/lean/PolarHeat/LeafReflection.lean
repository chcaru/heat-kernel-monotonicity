/-
A point symmetry acts by reversal in the translated exponential coordinates of the factor.
-/
import PolarHeat.LeafMotion
import PolarHeat.ReflectionStabilizer

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {D : Submodule ℝ T} {v w : T}

theorem reverse_exp (v : T) : q.move M.S (q.exp v) = q.exp (-v) := by
  apply q.inj
  rw [q.action M.symmetry,q.image,q.image,M.central_symmetry]

def reflect (D : Submodule ℝ T) (x : q.piece D) : q.piece D :=
  ⟨q.move M.S x, by
    obtain ⟨v,hv,he⟩ := x.property
    exact ⟨-v,D.neg_mem hv,by rw [← he,q.reverse_exp]⟩⟩

theorem twice (D : Submodule ℝ T) (x : q.piece D) : q.reflect D (q.reflect D x) = x := by
  apply Subtype.ext
  change q.move M.S (q.move M.S x) = _
  rw [← q.mul M.symmetry M.symmetry,M.involution,q.move_one]

def reflectIso (D : Submodule ℝ T) : q.piece D ≃ᵢ q.piece D where
  toFun := q.reflect D
  invFun := q.reflect D
  left_inv := q.twice D
  right_inv := q.twice D
  isometry_toFun := Isometry.of_dist_eq (fun x y => (q.move M.S).dist_eq x y)

namespace Leaf
variable {q} [FiniteDimensional ℝ T] (l : q.Leaf D)

def flip (x : q.piece D) : q.piece D ≃ᵢ q.piece D :=
  ((l.transport (represent x)).symm.trans (q.reflectIso D)).trans (l.transport (represent x))

theorem flip_twice (x : q.piece D) : Function.Involutive (l.flip x) := by
  intro y
  let e := l.transport (represent x)
  change e (q.reflect D (e.symm (e (q.reflect D (e.symm y))))) = y
  rw [IsometryEquiv.symm_apply_apply,q.twice,IsometryEquiv.apply_symm_apply]

theorem flip_model (x : q.piece D) (v : D) :
    l.flip x (l.transport (represent x) (q.param D v)) =
      l.transport (represent x) (q.param D (-v)) := by
  simp only [flip,IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply]
  exact congrArg _ (Subtype.ext (q.reverse_exp v))

theorem flip_self (x : q.piece D) : l.flip x x = x := by
  simpa only [neg_zero,q.param_zero,l.centered] using l.flip_model x 0

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
