/-
A diagonal sign change removes the first variations off the torus.
-/
import ClassicalGroups.Profile

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


def flipAt (i : Fin n) : unitary (Mat n) := by
  refine ⟨Matrix.diagonal (fun j => if j=i then -1 else 1),Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  apply Matrix.diagonal_eq_diagonal_iff.mpr
  intro j
  by_cases h : j=i <;> simp [h]

theorem flip_gen (i : Fin n) (x : Vec n) : ad (flipAt i) (gen x) = gen x := by
  symm
  rw [ad_iff]
  change generator _ * Matrix.diagonal _ = Matrix.diagonal _ * generator _
  rw [generator,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  exact Matrix.diagonal_eq_diagonal_iff.mpr fun _ => mul_comm _ _

theorem flip_rotation (h : i ≠ j) (c : ℂ) :
    ad (flipAt i) (rotation i j c) = -rotation i j c := by
  symm
  rw [ad_iff]
  change -_ * Matrix.diagonal _ = Matrix.diagonal _ * _
  ext a b
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply]
  simp only [Geometric.rotation,Geometric.off,Matrix.add_apply,Matrix.single_apply]
  by_cases ha : i=a
  · subst a
    by_cases hb : j=b
    · subst b; simp [h,h.symm]
    simp [h.symm,hb]
  by_cases hb : i=b
  · subst b
    by_cases hc : j=a
    · subst a; simp [h,h.symm]
    simp [h.symm,hc,ha]
  simp [ha,hb]

theorem Profile.rotation_zero (p : Profile n) (x : Vec n) (h : i ≠ j) (c : ℂ) :
    fderiv ℝ p.val (gen x) (rotation i j c) = 0 := by
  have he := p.gradient (flipAt i) (gen x) (rotation i j c)
  rw [flip_gen,flip_rotation h,map_neg] at he
  linarith


theorem first_on (b : Fin n) (t : ℝ) (z : E n) (x : Vec n) :
    fderiv ℝ (centralHeat b t z.1).val (gen z.2) (gen x) = D (angular x) (heat b t).val z := by
  have he := D_line (heat b t).smooth z (angular x)
  simp only [← profile_on,angular,Prod.snd_add,Prod.smul_snd,gen_add,gen_smul,Prod.fst_add,
    Prod.smul_fst,smul_zero,add_zero] at he
  exact ((centralHeat b t z.1).along _ _).unique he

theorem stationary_iff (b : Fin n) (t : ℝ) (z : E n) :
    (centralHeat b t z.1).Stationary (gen z.2) ↔ (heat b t).Critical z := by
  constructor
  · intro h i
    rw [Family.G,show column i = angular (ei i) from rfl,← first_on]
    exact h _ (tangent_center _ (Fin.pos b))
  intro h X hx
  rw [← (canonical_frame b).reconstruct X hx,map_sum]
  apply sum_eq_zero
  intro e _
  rw [map_smul]
  suffices fderiv ℝ (centralHeat b t z.1).val (gen z.2) (canonical n e) = 0 by rw [this,smul_zero]
  rcases e with i | ⟨⟨i,j⟩,a⟩
  · rw [canonical,balanced_eq,generator_smul,map_smul]
    change _ • fderiv ℝ _ _ (gen (ei i)) = _
    rw [first_on]
    rw [show D (angular (ei i)) (heat b t).val z = 0 from h i,smul_zero]
  rw [canonical,normalizedPair]
  split
  next hi => rw [map_smul,Profile.rotation_zero _ _ hi.ne,smul_zero]
  exact map_zero _


theorem second_on (b : Fin n) (t : ℝ) (z : E n) (x : Vec n) :
    (centralHeat b t z.1).form (gen z.2) (gen x) (gen x) = H (heat b t) z (angular x) := by
  have he := D_line (smooth_D (heat b t).smooth (angular x)) z (angular x)
  simp_rw [← first_on] at he
  simp only [angular,Prod.snd_add,Prod.smul_snd,gen_add,gen_smul,Prod.fst_add,
    Prod.smul_fst,smul_zero,add_zero] at he
  exact ((centralHeat b t z.1).along_field _ _ _).unique he
end
end HeatKernel.FirstFoot.Branches
