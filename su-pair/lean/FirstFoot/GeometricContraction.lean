/-
An additive functional on matrix directions. Reconstruction shows
it contracts every product of a linear functional with a coordinate
of the negative-trace inner product.
-/
import FirstFoot.GeometricPairFrame
import FirstFoot.GeometricDiagonalFrame

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def contract (b : Fin n) : (Mat n → ℂ) →+ ℂ where
  toFun f :=
    (1/(4*π^2):ℝ) • ((∑ i, f (axis b (Torus.unit i))) - (1/(n:ℝ)) • f (axis b 1)) +
      ∑ i, ∑ j ∈ Ioi i, (1/2:ℝ) • (f (rotation i j 1) + f (rotation i j I))
  map_zero' := by simp
  map_add' f g := by
    have he (i j : Fin n) :
        f (rotation i j 1) + g (rotation i j 1) + (f (rotation i j I) + g (rotation i j I)) =
        f (rotation i j 1) + f (rotation i j I) + (g (rotation i j 1) + g (rotation i j I)) :=
      add_add_add_comm _ _ _ _
    simp only [Pi.add_apply,he,smul_add,smul_sub,sum_add_distrib]
    abel

theorem contract_congr (b : Fin n) {f g : Mat n → ℂ} (h : ∀ X, Tangent X → f X = g X) :
    contract b f = contract b g := by
  have he (i j : Fin n) (hij : j ∈ Ioi i) (c : ℂ) : f (rotation i j c) = g (rotation i j c) :=
    h _ (tangent_rotate (mem_Ioi.mp hij).ne _)
  have ha (v : Vec n) : f (axis b v) = g (axis b v) := h _ (tangent_turn b v)
  simp only [contract,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ha]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [he i j hj,he i j hj]

theorem contract_linear (b : Fin n) {X : Mat n} (h : Tangent X) (L : Mat n →ₗ[ℝ] ℂ) :
    contract b (fun A => pairing A X • L A) = L X := by
  have hh := congrArg L (h.reconstruct)
  rw [← h.project_eq b] at hh
  simp only [project,piece,map_add,map_sub,map_sum,map_smul] at hh
  exact hh

variable {ι : Type} [Fintype ι]

/-- The resolution of the identity obeyed by any orthonormal basis,
and more generally by any Parseval frame. -/
structure Frame (B : ι → Mat n) : Prop where
  tangent : ∀ i, Tangent (B i)
  reconstruct : ∀ X, Tangent X → (∑ i, pairing X (B i) • B i) = X

theorem Frame.contract_eq {B : ι → Mat n} (h : Frame B) (b : Fin n)
    (Q : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℂ) :
    contract b (fun A => Q A A) = ∑ i, Q (B i) (B i) := by
  let f := fun i (A : Mat n) => pairing A (B i) • Q A (B i)
  have hf : contract b (fun A => Q A A) = contract b (∑ i, f i) := by
    refine contract_congr b fun X hX => ?_
    have he := congrArg (Q X) (h.reconstruct X hX)
    simp only [map_sum,map_smul] at he
    rw [Finset.sum_apply]
    exact he.symm
  rw [hf,map_sum]
  exact sum_congr rfl fun i _ => contract_linear b (h.tangent i) (Q.flip (B i))

end
end HeatKernel.FirstFoot.Geometric
