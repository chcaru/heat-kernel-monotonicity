/-
Transport a frame by a unitary conjugation. A cyclic function
has a cyclic Laplacian on unitary similarity classes.
-/
import FirstFoot.GeometricCriterion

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

def turn (U : unitary (Mat n)) : Mat n →ₗ[ℝ] Mat n where
  toFun X := (U : Mat n) * X * star (U : Mat n)
  map_add' _ _ := by rw [mul_add,add_mul]
  map_smul' _ _ := by rw [mul_smul_comm,smul_mul_assoc]; rfl

theorem turn_cancel (U : unitary (Mat n)) (X : Mat n) : turn U (turn (star U) X) = X := by
  change (U : Mat n) * (star (U:Mat n) * X * star (star (U:Mat n))) * star (U:Mat n) = X
  rw [star_star,← mul_assoc,← mul_assoc,U.property.2,one_mul,mul_assoc,U.property.2,mul_one]

theorem turn_tangent (U : unitary (Mat n)) {X : Mat n} (hX : Tangent X) :
    Tangent (turn U X) := by
  refine ⟨?_,(trace_conj U X).trans hX.2⟩
  change star ((U:Mat n) * X * star (U:Mat n)) = -((U:Mat n) * X * star (U:Mat n))
  rw [star_mul,star_mul,star_star,hX.1,neg_mul,mul_neg,mul_assoc]

theorem turn_pairing (U : unitary (Mat n)) (X Y : Mat n) :
    pairing (turn (star U) X) Y = pairing X (turn U Y) := by
  change (-((star (U:Mat n) * X * star (star (U:Mat n))) * Y).trace).re =
    (-(X * ((U:Mat n) * Y * star (U:Mat n))).trace).re
  rw [star_star,← mul_assoc X,Matrix.trace_mul_comm _ (star (U:Mat n))]
  simp only [mul_assoc]

theorem turn_frame (U : unitary (Mat n)) {ι : Type} [Fintype ι] {B : ι → Mat n}
    (h : Frame B) : Frame (turn U ∘ B) := by
  refine ⟨fun i => turn_tangent U (h.tangent i),?_⟩
  intro X hX
  have he := congrArg (turn U) (h.reconstruct _ (turn_tangent (star U) hX))
  simpa only [map_sum,map_smul,turn_pairing,turn_cancel,Function.comp_apply] using he

def Cyclic (G : Mat n → ℂ) : Prop := ∀ M N, G (M * N) = G (N * M)

theorem Cyclic.invariant {G : Mat n → ℂ} (h : Cyclic G) (U : unitary (Mat n)) (M : Mat n) :
    G (turn U M) = G M := by
  change G ((U:Mat n) * M * star (U:Mat n)) = _
  rw [h _ (star (U:Mat n)),← mul_assoc,U.property.1,one_mul]

theorem Cyclic.square {G : Mat n → ℂ} (h : Cyclic G) (U : unitary (Mat n)) (M X : Mat n) :
    Geometric.square G (turn U M) (turn U X) = Geometric.square G M X := by
  have he (r : ℝ) : trajectory (turn U M) (turn U X) r = turn U (trajectory M X r) := by
    rw [trajectory,← map_smul]
    have he' : NormedSpace.exp (turn U (r • X)) = turn U (NormedSpace.exp (r • X)) :=
      Matrix.exp_units_conj (Unitary.toUnits U) _
    rw [he',trajectory]
    simp only [turn,LinearMap.coe_mk,AddHom.coe_mk,← mul_assoc]
    rw [mul_assoc _ (star (U:Mat n)) (U:Mat n),U.property.1,mul_one]
  simp only [Geometric.square,secondOn,he,h.invariant]

theorem Cyclic.laplace {G : Mat n → ℂ} (h : Cyclic G) (hg : ContDiff ℝ 2 G)
    (b : Fin n) (U : unitary (Mat n)) (M : Mat n) :
    Geometric.laplace b G (turn U M) = Geometric.laplace b G M := by
  rw [(turn_frame U (canonical_frame b)).laplace b hg,(canonical_frame b).laplace b hg]
  exact sum_congr rfl fun _ _ => h.square _ _ _

end
end HeatKernel.FirstFoot.MatrixHeat
