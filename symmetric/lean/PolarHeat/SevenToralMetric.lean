/-
Extension of the scale identity from the diagram to every toral direction.
-/
import PolarHeat.SevenCartanScale

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

def toral (a : Fin 7 → V) : V →ₗ[ℝ] M a where
  toFun := H a
  map_add' x y := by
    rw [H,H,H,← map_add]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [diagOp,h,inner_add_left]
  map_smul' t x := by
    change H a (t • x) = t • H a x
    rw [H,H,← map_smul]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [diagOp,h,real_inner_smul_left]

lemma toral_dot (g : Diagram 1 a) (x y : V) :
    ⟪H a x,H a y⟫ = coefficient a (a 3) * ⟪x,y⟫ := by
  have hx : x ∈ Submodule.span ℝ (Set.range a) := by change x ∈ space a;rw [g.span]; trivial
  change ⟪toral a x,H a y⟫ = _
  induction hx using Submodule.span_induction with
  | mem t h =>
    obtain ⟨i,rfl⟩ := h
    exact (root_form g (root_simple a i) y).trans (by rw [simple_scale g])
  | zero => simp
  | add t w _ _ h k => rw [map_add,inner_add_left,h,k,inner_add_left,mul_add]
  | smul t x _ h => rw [map_smul,real_inner_smul_left,h,real_inner_smul_left];ring

end
end PolarHeat.Seven
