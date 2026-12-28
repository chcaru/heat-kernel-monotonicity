/-
Reduction of the real Hessian on each full matrix block to angular second variations.
-/
import ClassicalGroups.ExtendUnitary

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


@[simp] theorem gen_zero (n : ℕ) : gen (0:Vec n) = 0 := by
  ext i j
  simp [gen,generator]

theorem angular_step (S : Finset (Fin n)) : angular (step S).2 = step S := by
  rw [angular,← step_fst S,Prod.mk.eta]

theorem matrix_axis (b : Fin n) (t s r : ℝ) (S : Finset (Fin n)) :
    (centralHeat b t s).form (r • axis S) (axis S) (axis S) =
      H (heat b t) (atBlock S s r) (step S) := by
  have he := second_on b t (atBlock S s r) (step S).2
  rw [angular_step,axis_block,show (atBlock S s r).1 = s by simp [atBlock,origin]] at he
  exact he

theorem matrix_line (b : Fin n) (t s r : ℝ) (S : Finset (Fin n))
    (x : Vec n) (a : ℝ) :
    (centralHeat b t s).form (r • axis S) (gen x + a • axis S) (gen x + a • axis S) =
      H (heat b t) (atBlock S s r) (angular x + a • step S) := by
  have he := second_on b t (atBlock S s r) (x + a • (step S).2)
  rw [gen_add,gen_smul,axis_block,show (atBlock S s r).1 = s by simp [atBlock,origin],
    show angular (x + a • (step S).2) = angular x + a • step S by
      apply Prod.ext <;> simp [angular]] at he
  exact he

def Definite (p : Profile n) (X : Mat n) (A : Submodule ℝ (Mat n)) (d : ℝ) : Prop :=
  ∀ Y ∈ A, Tangent Y ∧ (Y ≠ 0 → 0 < d * p.form X Y Y)

theorem block_form {d : ℝ} (ht : T = S ∨ T = Sᶜ)
    (h : StrictOn (heat b t) (atBlock S s r) T d) (hx : X ∈ partSpace T)
    {a : ℝ} (ha : a = 0 ∨ 0 < d * H (heat b t) (atBlock S s r) (step S))
    (hn : X + a • axis S ≠ 0) :
    0 < d * (centralHeat b t s).form (r • axis S) (X + a • axis S) (X + a • axis S) := by
  obtain ⟨x,hx,U,hu,hX⟩ := part_diagonal hx ht
  have hf : Flat (step S) T := by rcases ht with rfl|rfl;exact step_flat_in _;exact step_flat_out _
  have hz : x ≠ 0 ∨ a ≠ 0 := by
    by_contra! he
    apply hn
    rw [hX,he.1,gen_zero,map_zero,he.2,zero_smul,add_zero]
  have ha' : X+a • axis S = ad U (gen x + a • axis S) := by rw [map_add,map_smul,hu,hX]
  have hh : r • axis S = ad U (r • axis S) := by rw [map_smul,hu]
  rw [ha',hh,Profile.matrix,matrix_line]
  exact h.definite (at_flat hf _ _) hf hx a hz ha


theorem part_form {d : ℝ} (ht : T = S ∨ T = Sᶜ)
    (h : StrictOn (heat b t) (atBlock S s r) T d) :
    Definite (centralHeat b t s) (r • axis S) (partSpace T) d := by
  intro Y hy
  refine ⟨(part_iff.mp hy).1,fun hn => ?_⟩
  simpa using block_form ht h hy (a := 0) (Or.inl rfl) (by simpa using hn)

theorem same_sign {u v d : ℝ} (hs : 0 < u*d) (he : 0 < u*v) : 0 < d*v := by
  apply pos_of_mul_pos_right _ (sq_nonneg u)
  rw [show u^2*(d*v) = (u*d)*(u*v) by ring]
  exact mul_pos hs he

theorem enlarged_form {d : ℝ} (ht : T = S ∨ T = Sᶜ)
    (h : StrictOn (heat b t) (atBlock S s r) T d)
    (hp : Point (heat b t) S s r) (hs : 0 < s*d) :
    Definite (centralHeat b t s) (r • axis S) (enlarged S T) d := by
  intro Y hy
  obtain ⟨A,hA,a,rfl⟩ := in_enlarged hy
  refine ⟨(MetricHeat.directions _).add_mem (part_iff.mp hA).1
    ((MetricHeat.directions _).smul_mem a (axis_tangent _ (Fin.pos b))),?_⟩
  exact block_form ht h hA (Or.inr (same_sign hs hp.radial))
end
end HeatKernel.FirstFoot.Branches
