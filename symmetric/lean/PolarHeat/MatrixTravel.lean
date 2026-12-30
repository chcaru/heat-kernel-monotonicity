/-
Transvections along commuting directions, transport by the stabilizer and the period test.
-/
import PolarHeat.IsotropyAction

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open NormedSpace

def travel (v : T) := exp (M.P v)
def point (v : T) := M.travel v M.o

theorem travel_mem (v : T) : M.travel v ∈ M.G := by
  simpa only [travel,finish] using M.path (M.mem v) 1

theorem travel_zero : M.travel 0 = 1 := by rw [travel,map_zero,exp_zero]

theorem travel_neg (v : T) : M.travel (-v) = star (M.travel v) := by
  have he := (M.inverse_flow (M.mem v) 1).symm
  simpa only [travel,map_neg,finish,flow,neg_smul,one_smul] using he

theorem travel_smul (v : T) (t : ℝ) : M.travel (t • v) = flow (M.P v) t := by
  rw [travel,map_smul]
  rfl

theorem travel_add (hc : Commute (M.P v) (M.P w)) :
    M.travel (v+w) = M.travel v * M.travel w := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  rw [travel,map_add]
  exact exp_add_of_commute hc

theorem travel_commute (hc : Commute (M.P v) (M.P w)) : Commute (M.travel v) (M.P w) :=
  hc.exp_left

theorem travel_action (hu : U ∈ M.K) (v : T) :
    U * M.travel v = M.travel (M.action U v) * U := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  have ht : SemiconjBy U (M.P v) (M.P (M.action U v)) := by
    rw [SemiconjBy,M.P_action hu,mul_assoc _ (star U),(M.unitary hu.1).2,mul_one]
  exact ht.exp_right.eq

theorem point_action (hu : U ∈ M.K) (v : T) :
    M.point (M.action U v) = U (M.point v) := by
  have he := DFunLike.congr_fun (M.travel_action hu v) M.o
  rw [mul_apply_eq_comp,mul_apply_eq_comp,hu.2] at he
  exact he.symm

theorem point_zero : M.point 0 = M.o := by rw [point,M.travel_zero];rfl

theorem point_add (hc : Commute (M.P v) (M.P w)) :
    M.point (v+w) = M.travel v (M.point w) := by
  rw [point,M.travel_add hc]
  rfl

theorem point_sub (hc : Commute (M.P v) (M.P w)) :
    M.point (v-w) = M.o ↔ M.point v = M.point w := by
  have hm : Commute (M.P (-w)) (M.P v) := by rw [map_neg];exact hc.symm.neg_left
  rw [← neg_add_eq_sub,M.point_add hm,M.travel_neg]
  have hi : Function.Injective (M.travel w) :=
    Function.LeftInverse.injective (g := fun z => star (M.travel w) z)
      (fun x => by dsimp only; rw [← mul_apply_eq_comp,(M.unitary (M.travel_mem w)).2];rfl)
  rw [← hi.eq_iff,← mul_apply_eq_comp,(M.unitary (M.travel_mem w)).1]
  rfl

end SymmetricPair
end
end PolarHeat
