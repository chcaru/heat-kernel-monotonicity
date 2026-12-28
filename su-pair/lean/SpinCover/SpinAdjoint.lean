/-
Real orthogonal changes of tangent coordinates preserve the metric and conjugate exponentials.
-/
import SpinCover.SpinMotion

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

structure Orthogonal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : Anti E) (U : Op E) : Prop where
  left : star U * U = 1
  right : U * star U = 1
  fixed : T.twist U = U

namespace Orthogonal

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {T : Anti E} {U : Op E}

theorem of_group (g : group T) : Orthogonal T (rep g) :=
  ⟨rep_left g,rep_right g,rep_fixed g⟩

theorem inv (h : Orthogonal T U) : Orthogonal T (star U) :=
  ⟨by rw [star_star,h.right],by rw [star_star,h.left],by rw [T.twist_star,h.fixed]⟩

theorem conjugate (h : Orthogonal T U) (g : group T) :
    ∃ g' : group T, rep g' = U * rep g * star U := by
  apply (rep_range (T:=T) _).mpr
  refine ⟨?_,?_,?_,?_⟩
  · rw [star_mul,star_star,star_mul,← mul_assoc U (star (rep g)),mul_assoc,mul_assoc,mul_assoc U (rep g),
      ← mul_assoc (star U) U,h.left,one_mul,← mul_assoc (star (rep g)),rep_left,one_mul,h.right]
  · rw [star_mul,star_star,star_mul,mul_assoc,mul_assoc,← mul_assoc (star U),h.left,
      one_mul,← mul_assoc (rep g),rep_right,one_mul,h.right]
  · rw [T.twist_mul,T.twist_mul,h.fixed,rep_fixed,h.inv.fixed]
  have d (A B : Op E) : LinearMap.det (A*B).toLinearMap = LinearMap.det A.toLinearMap *
      LinearMap.det B.toLinearMap :=
    LinearMap.det_comp A.toLinearMap B.toLinearMap
  rw [d,d,((rep_range (T:=T) _).mp (Set.mem_range_self g)).2.2.2,mul_one,← d,h.right]
  exact LinearMap.det_id

theorem tangent (h : Orthogonal T U) {X : Op E} (hx : X ∈ T.lie) :
    U * X * star U ∈ T.lie := by
  constructor
  · rw [star_mul,star_star,star_mul,Anti.skew hx,neg_mul,mul_neg,mul_assoc]
  rw [Anti.twist_mul,Anti.twist_mul,h.fixed,Anti.fixed hx,h.inv.fixed]

def adj (h : Orthogonal T U) : ↥T.lie →ₗ[ℝ] ↥T.lie :=
  LinearMap.codRestrict T.lie (((ContinuousLinearMap.mulLeftRight ℝ (Op E) U (star U)).toLinearMap).comp
    T.lie.subtype) fun X => h.tangent X.property

theorem adj_val (h : Orthogonal T U) (X : T.lie) :
    (h.adj X).val = U * X.val * star U := rfl

theorem undo (h : Orthogonal T U) (X : T.lie) : h.inv.adj (h.adj X) = X := by
  apply Subtype.ext
  rw [adj_val,adj_val,star_star,← mul_assoc,← mul_assoc,h.left,one_mul,mul_assoc,h.left,mul_one]

theorem onto (h : Orthogonal T U) : Function.Surjective h.adj := by
  intro X
  exact ⟨h.inv.adj X,Subtype.ext (by
    rw [adj_val,adj_val,star_star,← mul_assoc,← mul_assoc,h.right,one_mul,mul_assoc,h.right,mul_one])⟩
theorem form (h : Orthogonal T U) (X Y : T.lie) :
    traceForm (h.adj X).val (h.adj Y).val = traceForm X.val Y.val := by
  rw [traceForm,traceForm,adj_val,adj_val,star_mul,star_star,star_mul,
    ← mul_assoc U (star X.val),mul_assoc,mul_assoc,mul_assoc U Y.val,← mul_assoc (star U) U,h.left,one_mul,
    ← mul_assoc (star X.val),← mul_assoc,tr_cycle,h.left,one_mul]

theorem project (h : Orthogonal T U) (X : T.lie) (s : ℝ) :
    rep (ray (h.adj X).property s) = U * rep (ray X.property s) * star U := by
  letI : NormedAlgebra ℚ (Op E) := NormedAlgebra.restrictScalars ℚ ℝ (Op E)
  rw [rep_ray,rep_ray,adj_val,← smul_mul_assoc,← mul_smul_comm]
  exact NormedSpace.exp_units_conj (⟨_,_,h.right,h.left⟩ : (Op E)ˣ) _

end

end Orthogonal
end
end HeatKernel.Spin
