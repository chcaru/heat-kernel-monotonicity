/-
Stationarity, Hessian and conjugation in exponential coordinates.
-/
import ClassicalGroups.Action

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


structure Profile (n : ℕ) where
  val : Mat n → ℝ
  smooth : ContDiff ℝ 2 val
  inv : ∀ (U : unitary (Mat n)) X, val (ad U X) = val X

namespace Profile
variable (p : Profile n)

def Stationary (X : Mat n) := ∀ Y, Tangent Y → fderiv ℝ p.val X Y = 0

def form (X : Mat n) := second p.val X

def Radical (X Y : Mat n) := Tangent Y ∧ ∀ V, Tangent V → p.form X Y V = 0

theorem symm (X Y Z : Mat n) : p.form X Y Z = p.form X Z Y :=
  p.smooth.contDiffAt.isSymmSndFDerivAt (by simp) |>.eq Y Z

theorem along (X Y : Mat n) :
    HasDerivAt (fun r : ℝ => p.val (X+r • Y)) (fderiv ℝ p.val X Y) 0 := by
  simpa only [zero_smul,add_zero] using d_line (p.smooth.differentiable (by norm_num)) X Y 0

theorem along_field (X Y Z : Mat n) :
    HasDerivAt (fun r : ℝ => fderiv ℝ p.val (X+r • Y) Z) (p.form X Y Z) 0 := by
  simpa only [zero_smul,add_zero] using! d_field p.smooth X Y Z 0

theorem gradient (U : unitary (Mat n)) (X Y : Mat n) :
    fderiv ℝ p.val (ad U X) (ad U Y) = fderiv ℝ p.val X Y := by
  have h := p.along (ad U X) (ad U Y)
  simp_rw [← map_smul,← map_add,p.inv] at h
  exact h.unique (p.along X Y)

theorem matrix (U : unitary (Mat n)) (X Y Z : Mat n) :
    p.form (ad U X) (ad U Y) (ad U Z) = p.form X Y Z := by
  have h := p.along_field (ad U X) (ad U Y) (ad U Z)
  simp_rw [← map_smul,← map_add,p.gradient] at h
  exact h.unique (p.along_field X Y Z)

theorem conjugate (U : unitary (Mat n)) (X : Mat n) :
    p.Stationary (ad U X) ↔ p.Stationary X := by
  constructor
  · intro h Y hy
    rw [← p.gradient U,h _ (tangent_conj _ hy)]
  intro h Y hy
  rw [← p.gradient (star U),back,h _ (tangent_conj _ hy)]

theorem null_conj (U : unitary (Mat n)) (X Y : Mat n) :
    p.Radical (ad U X) (ad U Y) ↔ p.Radical X Y := by
  rw [Radical,Radical,ad_tangent]
  refine and_congr_right fun _ => ⟨fun h Z hz => ?_,fun h Z hz => ?_⟩
  · rw [← p.matrix U,h _ (tangent_conj _ hz)]
  rw [← p.matrix (star U),back,back,h _ (tangent_conj _ hz)]

end Profile


local instance ratN : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℂ _

def centralHeat (b : Fin n) (t s : ℝ) : Profile n where
  val := space (Fin.pos b) (time t s) (scalar b 1)
  smooth := space_smooth _ (time_pos _ _) _
  inv U X := by
    unfold space
    apply congrArg Complex.re
    apply field_conj _ _ U
    have h : SemiconjBy U.val X (ad U X) := (from_ad U X).symm
    rw [scalar_eq,smul_mul_assoc,one_mul,smul_mul_assoc,smul_mul_assoc,one_mul,mul_smul_comm,h.exp_right.eq]

def gen (x : Vec n) := generator (center x)

theorem profile_on (b : Fin n) (t : ℝ) (z : E n) :
    (centralHeat b t z.1).val (gen z.2) = (heat b t).val z := by
  change space _ _ _ (generator _) = plane b 1 (time t z.1) (center z.2)
  rw [space,scalar_eq,smul_mul_assoc,one_mul,exponential,plane]

theorem gen_add (x y : Vec n) : gen (x+y) = gen x+gen y := by
  unfold gen
  rw [center_add]
  ext i j
  by_cases h : i = j <;> simp [generator,h,add_mul]

theorem gen_smul (r : ℝ) (x : Vec n) : gen (r • x) = r • gen x := by
  rw [gen,center_mul,generator_smul,gen]
end
end HeatKernel.FirstFoot.Branches
