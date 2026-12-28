/-
The projection and trace-free axis of a two-block spectrum.
-/
import ClassicalGroups.Flips

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


def P (S : Finset (Fin n)) : Mat n := Matrix.diagonal fun i => if i ∈ S then 1 else 0

def axis (S : Finset (Fin n)) := gen (step S).2

def period := (2*π*Complex.I:ℂ)

def affine (n k : ℕ) (r : ℝ) (X : Mat n) :=
  ((r:ℂ)*period) • (X - ((k:ℂ)/n) • (1:Mat n))

theorem project (S : Finset (Fin n)) : P S * P S = P S := by
  rw [P,Matrix.diagonal_mul_diagonal]
  exact Matrix.diagonal_eq_diagonal_iff.mpr fun i => by split <;> simp

theorem project_star (S : Finset (Fin n)) : star (P S) = P S := by
  rw [P,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  apply Matrix.diagonal_eq_diagonal_iff.mpr
  intro i
  by_cases h : i ∈ S <;> simp [h]

theorem project_compl (S : Finset (Fin n)) : P Sᶜ = 1-P S := by
  ext i j
  by_cases h : i=j
  · by_cases hi : i ∈ S <;> simp [h.symm,P,hi]
  simp [P,h]

theorem project_trace (S : Finset (Fin n)) : (P S).trace = S.card := by
  simp [P,Matrix.trace]

theorem axis_formula (S : Finset (Fin n)) :
    axis S = period • (P S - ((S.card:ℂ)/n) • (1:Mat n)) := by
  ext i j
  by_cases h : i=j
  · subst j
    by_cases hi : i ∈ S <;> simp [axis,gen,generator,center,step_val,P,hi,period] <;> ring
  simp [axis,gen,generator,P,h]

theorem axis_ray (S : Finset (Fin n)) (r : ℝ) :
    generator (ray S r) = r • axis S := generator_smul _ _

theorem axis_block (S : Finset (Fin n)) (s r : ℝ) :
    gen (atBlock S s r).2 = r • axis S := by rw [gen,center_block,axis_ray]

theorem affine_eq (S : Finset (Fin n)) (r : ℝ) :
    affine n S.card r (P S) = r • axis S := by
  rw [axis_formula,affine,mul_smul,Complex.coe_smul]

theorem axis_tangent (S : Finset (Fin n)) (hn : 0 < n) : Tangent (axis S) :=
  tangent_center _ hn


theorem project_mul_compl (S : Finset (Fin n)) : P S * P Sᶜ = 0 := by
  rw [project_compl,mul_sub,mul_one,project,sub_self]

theorem compl_mul_project (S : Finset (Fin n)) : P Sᶜ * P S = 0 := by
  rw [project_compl,sub_mul,one_mul,project,sub_self]

theorem ad_axis (ha : ad U (P S) = P S) : ad U (axis S) = axis S := by
  rw [axis_formula,ad_C,map_sub,ha,ad_C,ad_one]

theorem axis_trace (S : Finset (Fin n)) (hn : 0 < n) :
    (P S * axis S * P S).trace = period * (q n S.card:ℂ) := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [axis_formula,mul_smul_comm,mul_sub,project,mul_smul_comm,mul_one,smul_mul_assoc,
    sub_mul,smul_mul_assoc,project]
  rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,project_trace,smul_eq_mul,smul_eq_mul]
  congr 1
  simp only [q,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sub]
  field_simp

theorem axis_ne (h : Small S) : axis S ≠ 0 := by
  obtain ⟨i,j,hc⟩ := h.cut
  intro he
  have hh := axis_trace S (Fin.pos i)
  rw [he,mul_zero,zero_mul,Matrix.trace_zero] at hh
  exact (mul_ne_zero nonzero_period (Complex.ofReal_ne_zero.mpr (q_pos hc).ne')) hh.symm

theorem axis_cost (S : Finset (Fin n)) (hn : 0 < n) :
    cost (axis S) = (2*π)^2 * q n S.card := by
  have he := sum_by_mem (S := S) (f := fun i => (center (step S).2 i)^2)
    (a := (1-S.card/(n:ℝ))^2) (b := (0-S.card/(n:ℝ))^2)
    (fun i hi => by simp [center,step_val,hi]) (fun i hi => by simp [center,step_val,hi])
  rw [axis,gen,square_cost,he]
  unfold q
  field_simp
  ring
end
end HeatKernel.FirstFoot.Branches
