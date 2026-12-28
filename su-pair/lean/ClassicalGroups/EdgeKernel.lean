/-
The open determinant at a genuine geodesic through the first central element.
-/
import ClassicalGroups.OpenColumn

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


open Turns Transitions

def axis (m : ℕ) := generator (Transitions.lift (0 : Fin (m+1)) 1)

theorem tangent (m : ℕ) : Geometric.Tangent (axis m) :=
  ⟨skew _,traceless.mpr (lift_sum _ _)⟩

def pointAt (m : ℕ) (D : ℝ) := Transitions.scalar (0 : Fin (m+1)) 1 *
  ray (axis m) (tangent m).path D

def K (m : ℕ) (T D : ℝ) := Weyl.density (π^2/T) (pointAt m D)

theorem point_zero (m : ℕ) :
    pointAt m 0 = Transitions.scalar (0 : Fin (m+1)) 1 := by
  apply Subtype.ext
  change _ * NormedSpace.exp ((0:ℝ) • axis m) = _
  simp

theorem K_zero (m : ℕ) (T : ℝ) : K m T 0 = F (0:Fin (m+1)) (π^2/T) := by
  rw [K,point_zero]

theorem K_space (m : ℕ) (ht : 0 < T) :
    K m T = fun D => space (Nat.succ_pos m) (π^2/T) (Transitions.scalar 0 1) (D • axis m) := by
  funext D
  exact (space_ray _ (flip_pos ht) _ (tangent m) _).symm

theorem coords (m : ℕ) (D : ℝ) : Coordinates (pointAt m D).val (-coord m D) := by
  refine ⟨by simp [sum_neg_distrib,coord_sum],1,?_⟩
  have he : -coord m D = Transitions.lift 0 1 + D • Transitions.lift 0 1 := by
    funext i
    cases i using Fin.cases <;> simp [coord,split,aux,Transitions.lift,move] <;> ring
  change point (Transitions.lift 0 1) * NormedSpace.exp (D • axis m) * 1 = 1 * point (-coord m D)
  rw [he,axis,← generator_smul,exponential,point_add,mul_one,one_mul]

theorem K_wrap (m : ℕ) (ht : 0 < T) (D : ℝ) :
    K m T D = Lattice.wrap T (coord m D) / Turns.scale (m+1) T := by
  rw [K,Weyl.density_eq (Nat.succ_pos m) (flip_pos ht),ShortTime.flip_flip,value_eq _ _ (coords m D),
    Lattice.inversion]


def speed (m : ℕ) (T : ℝ) := 2*T/↑(m+1:ℕ)
def bend (m : ℕ) (T : ℝ) := T-T/↑(m+1:ℕ)
def prefactor (m : ℕ) (T : ℝ) :=
  factorials m / (π^m * Lattice.constant m * Turns.scale (m+1) T) * exp (T/↑(m+1:ℕ)-T)

theorem prefactor_pos (m : ℕ) (ht : 0 < T) : 0 < prefactor m T := by
  have := factorials_pos m
  have := Lattice.constant_pos m
  have := Turns.scale_pos (Nat.succ_pos m) ht
  unfold prefactor
  positivity

def damp (m : ℕ) (T D : ℝ) :=
  exp (-speed m T*D) * exp (bend m T*D^2) * sinc (π*D)^m

def signedBank (m : ℕ) (T D : ℝ) := (-1:ℝ)^m * exp T * bank m T D 1

theorem separation (m : ℕ) (T D : ℝ) :
    exp (↑(m+1:ℕ)*(T*aux m D^2)) / exp (T*D^2) * exp (-speed m T*D) *
        exp (bend m T*D^2) = exp (T/↑(m+1:ℕ)-T) * exp T := by
  rw [← exp_sub,← exp_add,← exp_add,← exp_add,speed,bend,aux]
  congr 1
  field_simp
  ring

theorem K_bank (m : ℕ) (ht : 0 < T) (h : ¬ wall D) :
    K m T D * damp m T D * D^m = prefactor m T * signedBank m T D := by
  have hd : D ≠ 0 := by rintro rfl; simp [wall] at h
  have hp := pi_pos
  have hs : sin (π*D) ≠ 0 := h
  have hf := Lattice.constant_pos m
  have hc := Turns.scale_pos (Nat.succ_pos m) ht
  rw [K_wrap m ht,wrap]
  change Weyl.levels T (coord m D) 0 / _ / _ * _ * _ = _
  rw [normal_coord m h,lift_formula h ht (bank_expansion m ht D),damp,signedBank,prefactor,
    sinc_of_ne_zero (mul_ne_zero hp.ne' hd),div_pow,mul_pow π]
  have he : (-1:ℝ)^m * (-1)^m = 1 := by rw [← mul_pow];simp
  have hl := separation m T D
  rw [mul_comm π D] at hs
  field_simp at hl ⊢
  rw [sq ((-1:ℝ)^m),he,mul_one,hl]
end
end HeatKernel.FirstFoot.EdgeJets
