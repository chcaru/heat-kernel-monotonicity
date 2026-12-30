/-
Rigidity of the ordinary polar representation in all dimensions greater than six.
-/
import PolarHeat.GrassmannMatrixSystem
import PolarHeat.GrassmannCentralizer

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

theorem system_rigid (hs : 0 < s) : (system e).Rigid := by
  constructor
  · intro A ha
    obtain ⟨B,rfl⟩ : ∃ B, oper (Index s) B = A := (oper (Index s)).surjective A
    have hc (p : Row s) (i : Fin 3) : Commute B (horizontal p i) := by
      have h := ha (e.symm (single p i 1))
      rw [system_apply,e.apply_symm_apply,block_single,commute_iff_eq,← map_mul,← map_mul] at h
      exact (oper (Index s)).injective h
    obtain ⟨c,hc⟩ := block_centralizer B hc
    exact ⟨c,by rw [hc,map_smul,map_one]⟩
  change LinearMap.trace ℝ (Space s) (oper (Index s) (pole s)).toLinearMap ≠ 0
  rw [oper_trace,pole_trace]
  exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hs.ne')

end ThreePlane
end
end PolarHeat
