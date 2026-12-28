/-
Every off-diagonal block direction is the velocity of a unitary conjugacy.
-/
import ClassicalGroups.OrbitCurves

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


def solveBracket (S : Finset (Fin n)) (r : ℝ) (Y : Mat n) :=
  ((r:ℂ) * period)⁻¹ • (Y*P S - P S*Y)

theorem solve_tangent (S : Finset (Fin n)) (r : ℝ) (h : Tangent Y) :
    Tangent (solveBracket S r Y) := by
  have ha : star ((r:ℂ)*period)⁻¹ = -((r:ℂ)*period)⁻¹ := by
    simp [period]
  unfold solveBracket
  constructor
  · rw [star_smul,ha,star_sub,star_mul,star_mul,h.1,project_star,neg_mul,mul_neg,
      neg_sub_neg,neg_smul]
  rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self,smul_zero]

theorem Off.double (h : Off S Y) :
    (Y*P S - P S*Y)*P S - P S*(Y*P S - P S*Y) = Y := by
  rw [sub_mul,mul_sub,mul_assoc Y,project,← mul_assoc (P S),← mul_assoc (P S),
    project,h.1,sub_zero,zero_sub,sub_neg_eq_add,add_comm,h.plus]

theorem bracket_affine (S : Finset (Fin n)) (r : ℝ) (Z : Mat n) :
    Z * (r • axis S) - (r • axis S)*Z = ((r:ℂ)*period) • (Z * P S - P S * Z) := by
  rw [← affine_eq,affine,mul_smul_comm,smul_mul_assoc,← smul_sub,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_sub_sub_cancel_right]

theorem Off.velocity (h : Off S Y) (ht : Tangent Y) (hr : r ≠ 0) :
    Velocity (Orbit (r • axis S)) (r • axis S) Y := by
  have he := bracket_curve (r • axis S) (solve_tangent S r ht)
  rw [bracket_affine,solveBracket,smul_mul_assoc,mul_smul_comm,← smul_sub,h.double,
    smul_inv_smul₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (show period ≠ 0 from nonzero_period))] at he
  exact he

theorem Point.locus (h : Point (heat b t) S s r) :
    r • axis S ∈ (centralHeat b t s).locus := by
  have he := (stationary_iff b t _).mpr h.critical
  rw [axis_block,show (atBlock S s r).1 = s by simp [atBlock,origin]] at he
  exact ⟨(MetricHeat.directions _).smul_mem r (axis_tangent _ (Fin.pos b)),he⟩

theorem Point.off_null (h : Point (heat b t) S s r) (ht : Tangent Y) (ho : Off S Y) :
    (centralHeat b t s).Radical (r • axis S) Y :=
  Profile.velocity_null _ ((ho.velocity ht h.ne).mono (Profile.orbit_sub _ h.locus))
end
end HeatKernel.FirstFoot.Branches
