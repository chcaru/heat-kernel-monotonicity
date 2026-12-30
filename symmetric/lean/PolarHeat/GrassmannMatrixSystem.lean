/-
The rotation-block system of the real Grassmannian in arbitrary linear coordinates.
-/
import PolarHeat.GrassmannLinearBlocks

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (e : T ≃ₗ[ℝ] Tangent s)

def blocks : T →L[ℝ] Op (Space s) := LinearMap.toContinuousLinearMap {
  toFun := fun x => oper (Index s) (block (e x))
  map_add' := fun x y => by rw [map_add,block_add,map_add]
  map_smul' := fun r x => by rw [map_smul,block_smul,map_smul,RingHom.id_apply] }

def system : CartanMatrix.System T (Space s) where
  P := blocks e
  inj := (oper (Index s)).injective.comp (block_inj.comp e.injective)
  skew x := block_skew (e x)
  S := oper (Index s) (pole s)
  square := by rw [← map_mul,pole_square,map_one]
  orthogonal := pole_orthogonal s
  odd x := by
    change _ * oper (Index s) (block (e x)) = -(oper (Index s) (block (e x)) * _)
    rw [← map_mul,← map_mul,pole_odd,map_neg]

lemma system_apply (x : T) : (system e).P x = oper (Index s) (block (e x)) := rfl

end ThreePlane
end
end PolarHeat
