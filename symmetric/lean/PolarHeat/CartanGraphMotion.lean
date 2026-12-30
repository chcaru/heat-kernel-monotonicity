/-
Orthogonal transformations which act on the comparison space by simultaneous conjugation.
-/
import PolarHeat.StableCartanFlow
import PolarHeat.CartanGraphDerivative
import PolarHeat.CartanGraphSymmetry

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

def Carries (U : Op H) (V : Op G) := ∀ ⦃X Y⦄, (X,Y) ∈ L.graph R →
  (U*X*star U,V*Y*star V) ∈ L.graph R

structure Paired (U : Op H) (V : Op G) : Prop where
  left : U ∈ unitary (Op H)
  right : V ∈ unitary (Op G)
  forward : L.Carries R U V
  backward : L.Carries R (star U) (star V)

variable {L R}

theorem Paired.inv (h : L.Paired R A C) : L.Paired R (star A) (star C) := by
  refine ⟨⟨by rw [star_star];exact h.left.2,by rw [star_star];exact h.left.1⟩,
    ⟨by rw [star_star];exact h.right.2,by rw [star_star];exact h.right.1⟩,h.backward,?_⟩
  rw [star_star,star_star]
  exact h.forward

lemma Carries.mul (h : L.Carries R A C) (g : L.Carries R B D) :
    L.Carries R (A*B) (C*D) := by
  intro X Y hx
  simpa only [star_mul,mul_assoc] using h (g hx)

theorem Paired.mul (h : L.Paired R A C) (g : L.Paired R B D) :
    L.Paired R (A*B) (C*D) := by
  refine ⟨mul_mem h.left g.left,mul_mem h.right g.right,h.forward.mul g.forward,?_⟩
  rw [star_mul,star_mul]
  exact g.backward.mul h.backward

end System

end CartanMatrix
end
end PolarHeat
