/-
Splitting a trace-free skew matrix across a pair of complementary projections.
-/
import ClassicalGroups.BlockForm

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

theorem sandwich_skew (S : Finset (Fin n)) (h : Tangent X) :
    star (P S * X * P S) = -(P S * X * P S) := by
  rw [star_mul,star_mul,project_star,h.1,neg_mul,mul_neg,mul_assoc]

theorem sandwich_trace (S : Finset (Fin n)) (X : Mat n) :
    (P S * X * P S).trace = (P S * X).trace := by
  rw [Matrix.trace_mul_cycle,project]

theorem trace_re (h : star X = -X) : X.trace.re = 0 := by
  have hh := congrArg (fun A : Mat n => A.trace.re) h
  simp [Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose] at hh
  linarith

theorem subtract_axis (hs : Small S) (hx : Tangent X) :
    ∃ a : ℝ, (P S * (X-a • axis S) * P S).trace = 0 := by
  obtain ⟨i,j,h⟩ := hs.cut
  let z := (P S * X * P S).trace
  have hz : z.re = 0 := trace_re (sandwich_skew _ hx)
  have hq := q_pos h
  refine ⟨z.im/(2*π*q n S.card),?_⟩
  rw [mul_sub,sub_mul,Matrix.trace_sub,mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,
    axis_trace _ (Fin.pos i),sub_eq_zero]
  change z = _
  apply Complex.ext <;> simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> simp [period,hz]
  field_simp

theorem split_corner (h : Tangent X) (he : (P S * X * P S).trace = 0) :
    P S * X * P S ∈ partSpace S ∧ P Sᶜ * X * P Sᶜ ∈ partSpace Sᶜ := by
  have hh : (P Sᶜ * X * P Sᶜ).trace = 0 := by
    rw [sandwich_trace] at he
    rw [sandwich_trace,project_compl,sub_mul,one_mul,Matrix.trace_sub,h.2,he,sub_zero]
  have hi (T : Finset (Fin n)) (hT : (P T * X * P T).trace = 0) :
      P T * X * P T ∈ partSpace T := by
    refine part_iff.mpr ⟨⟨sandwich_skew _ h,hT⟩,?_⟩
    rw [← mul_assoc,← mul_assoc,project,mul_assoc _ (P T),project]
  exact ⟨hi S he,hi Sᶜ hh⟩

def Off (S : Finset (Fin n)) (X : Mat n) : Prop :=
  P S * X * P S = 0 ∧ P Sᶜ * X * P Sᶜ = 0

theorem Off.plus (h : Off S X) : P S * X + X * P S = X := by
  have he := h.2
  rw [project_compl,sub_mul,one_mul,mul_sub,mul_one,sub_mul,h.1] at he
  rw [sub_zero,sub_sub,sub_eq_zero] at he
  exact he.symm


theorem off_part (h : X ∈ partSpace S) (g : Y ∈ partSpace Sᶜ)
    (hX : X = P S * Z * P S) (hY : Y = P Sᶜ * Z * P Sᶜ) : Off S (Z-X-Y) := by
  constructor
  · rw [mul_sub,mul_sub,sub_mul,sub_mul,(part_iff.mp h).2,other_corner' g,← hX,sub_self,sub_zero]
  rw [mul_sub,mul_sub,sub_mul,sub_mul,other_corner h,(part_iff.mp g).2,← hY,sub_zero,sub_self]

theorem whole (hs : Small S) (hx : Tangent X) :
    ∃ A ∈ partSpace S, ∃ B ∈ partSpace Sᶜ, ∃ a : ℝ, ∃ W,
      Tangent W ∧ Off S W ∧ X = A + B + a • axis S + W := by
  obtain ⟨a,ha⟩ := subtract_axis hs hx
  obtain ⟨i,_,_⟩ := hs.cut
  let Y := X - a • axis S
  have hy : Tangent Y :=
    (directions _).sub_mem hx ((directions _).smul_mem a (axis_tangent _ (Fin.pos i)))
  obtain ⟨h,g⟩ := split_corner hy ha
  refine ⟨_,h,_,g,a,_,
    (directions _).sub_mem ((directions _).sub_mem hy (part_iff.mp h).1) (part_iff.mp g).1,
    off_part h g rfl rfl,?_⟩
  unfold Y
  abel
end
end HeatKernel.FirstFoot.Branches
