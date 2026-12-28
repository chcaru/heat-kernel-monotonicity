/-
A real-linear infinitesimal unitary action and its commuting remainder.
-/
import ClassicalGroups.LawsInTime

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


open MetricHeat

def skewPart (Y : Mat n) := (1/2:ℝ) • (Y - star Y)

theorem skew_part (Y : Mat n) : star (skewPart Y) = -skewPart Y := by
  rw [skewPart,star_smul,star_trivial,star_sub,star_star,← neg_sub Y,smul_neg]

theorem skew_eq (h : Tangent Y) : skewPart Y = Y := by
  rw [skewPart,h.1]
  module

def motor (S : Finset (Fin n)) (r : ℝ) : Mat n →ₗ[ℝ] Mat n where
  toFun Y := solveBracket S r (skewPart Y)
  map_add' Y Z := by
    have hh : skewPart (Y+Z) = skewPart Y + skewPart Z := by
      rw [skewPart,star_add,skewPart,skewPart]
      module
    rw [hh,solveBracket,add_mul,mul_add,solveBracket,solveBracket,← smul_add]
    congr 1
    abel
  map_smul' a Y := by
    have hh : skewPart (a • Y) = a • skewPart Y := by
      rw [skewPart,skewPart,star_smul,star_trivial]
      module
    rw [hh,solveBracket,solveBracket,RingHom.id_apply,smul_mul_assoc,mul_smul_comm,← smul_sub,smul_comm]

theorem motor_tangent (S : Finset (Fin n)) (r : ℝ) (Y : Mat n) :
    Tangent (motor S r Y) := by
  have ha : star ((r:ℂ)*period)⁻¹ = -((r:ℂ)*period)⁻¹ := by simp [period]
  change Tangent (solveBracket _ _ (skewPart Y))
  unfold solveBracket
  constructor
  · rw [star_smul,ha,star_sub,star_mul,star_mul,skew_part,project_star,neg_mul,mul_neg,
      neg_sub_neg,neg_smul]
  rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self,smul_zero]

def sweep (S : Finset (Fin n)) (r : ℝ) (Y : Mat n) :=
  motor S r Y * (r • axis S) - (r • axis S) * motor S r Y

theorem sweep_tangent (S : Finset (Fin n)) (r : ℝ) (Y : Mat n) (hn : 0 < n) :
    Tangent (sweep S r Y) := by
  have hx : Tangent (r • axis S) := (directions _).smul_mem _ (axis_tangent S hn)
  exact (bracket_curve _ (motor_tangent S r Y)).tangent (by
    rintro Z ⟨U,rfl⟩
    exact tangent_conj U hx)


theorem sweep_eq (S : Finset (Fin n)) (hr : r ≠ 0) (h : Tangent Y) :
    sweep S r Y = (Y*P S - P S*Y)*P S - P S*(Y*P S - P S*Y) := by
  rw [sweep,bracket_affine,show motor S r Y = solveBracket S r (skewPart Y) from rfl,
    skew_eq h,solveBracket,smul_mul_assoc,mul_smul_comm,← smul_sub,
    smul_inv_smul₀ (period_ne hr)]

theorem remains (S : Finset (Fin n)) (hr : r ≠ 0) (h : Tangent Y) :
    Y - sweep S r Y = P S * Y * P S + P Sᶜ * Y * P Sᶜ := by
  rw [sweep_eq S hr h,sub_mul,mul_sub,mul_assoc Y,project,← mul_assoc (P S),
    ← mul_assoc (P S),project,project_compl,sub_mul,one_mul,mul_sub,mul_one,sub_mul]
  abel

theorem remains_comm (S : Finset (Fin n)) (hr : r ≠ 0) (h : Tangent Y) :
    P S * (Y - sweep S r Y) = (Y - sweep S r Y) * P S := by
  rw [remains S hr h,mul_add,add_mul,← mul_assoc,← mul_assoc,project,
    ← mul_assoc (P S),← mul_assoc (P S),project_mul_compl,zero_mul,zero_mul,
    mul_assoc _ (P S),project,mul_assoc _ (P Sᶜ),compl_mul_project,mul_zero]
end
end HeatKernel.FirstFoot.Branches
