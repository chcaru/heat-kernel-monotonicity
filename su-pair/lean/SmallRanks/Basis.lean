/-
Compute increments in a fixed eigenbasis. The basis need not have
determinant one. The formulas preserve matrix products and the
trace metric.
-/
import CommonRay.Intrinsic

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians MetricHeat
variable {n : ℕ} {u : Vec n} {d : ℕ} {B : Fin d → Mat n}

def view (U : unitary (Mat n)) (g : SU n) := MatrixHeat.turn (star U) g.val

theorem view_explicit (U : unitary (Mat n)) (g : SU n) :
    view U g = star (U:Mat n) * g.val * (U:Mat n) := by
  change star (U:Mat n)*g.val*star (star (U:Mat n)) = _
  rw [star_star]

theorem view_one (U : unitary (Mat n)) : view U 1 = 1 := by
  rw [view_explicit]
  change star (U:Mat n)*1*(U:Mat n) = _
  rw [mul_one,U.property.1]

theorem view_mul (U : unitary (Mat n)) (a b : SU n) :
    view U (a*b) = view U a * view U b := by
  simp only [view_explicit]
  change star (U:Mat n)*(a.val*b.val)*(U:Mat n) = _
  rw [← mul_assoc _ (star (U:Mat n)*b.val),← mul_assoc _ (star (U:Mat n)),
    mul_assoc _ (U:Mat n) (star (U:Mat n)),U.property.2,mul_one,mul_assoc _ a.val]

theorem view_inv (U : unitary (Mat n)) (a : SU n) :
    view U a⁻¹ = star (view U a) := by
  rw [view_explicit,view_explicit,star_mul,star_mul,star_star,← mul_assoc]
  rfl

theorem view_injective (U : unitary (Mat n)) : Function.Injective (view U) := by
  intro a b he
  have hh := congrArg (MatrixHeat.turn U) he
  rw [view,view,turn_cancel,turn_cancel] at hh
  exact Subtype.ext hh

theorem view_group (U : unitary (Mat n)) (a : SU n) :
    view U a ∈ Matrix.specialUnitaryGroup (Fin n) ℂ :=
  CommonRay.turn_group _ a.property

theorem view_eq (U : unitary (Mat n)) (a : SU n) :
    view U a = point u ↔ a.val * (U:Mat n) = (U:Mat n) * point u := by
  rw [view_explicit,mul_assoc]
  constructor
  · intro he
    rw [← he,← mul_assoc,U.property.2,one_mul]
  intro he
  rw [he,← mul_assoc,U.property.1,one_mul]

theorem from_view (U : unitary (Mat n)) (a : SU n) (he : view U a = point u) :
    MatrixHeat.turn U (point u) = a.val := by
  rw [← he,view,turn_cancel]

theorem view_length (hn : 0 < n) (h : Axes B) (a b : SU n) (U : unitary (Mat n)) :
    ∃ g : ℝ → Mat n, HasLength g (h.space.dist a b) ∧
      g 0 = 1 ∧ g 1 = view U (a⁻¹*b) := by
  letI := h.space.toPseudoMetricSpace
  obtain ⟨v,⟨hv,V,he⟩,_,hh,_⟩ := CommonRay.intrinsic hn h a b
  have hl := CommonRay.turn_length (star U) (CommonRay.turn_length V
    (point_length hv 0 (by norm_num : (0:ℝ) ≤ 1)))
  rw [← hh,Real.sqrt_sq dist_nonneg,one_mul] at hl
  refine ⟨_,hl,?_,?_⟩
  · simp only [mul_zero,add_zero,zero_smul,point_zero]
    have hz : MatrixHeat.turn V 1 = 1 := by
      change (V:Mat n)*1*star (V:Mat n) = 1
      rw [mul_one,V.property.2]
    rw [hz]
    exact view_one U
  simp only [one_mul,zero_add,one_smul,from_view V (a⁻¹*b) ((view_eq V _).mpr he)]
  rfl

end
end HeatKernel.FirstFoot.SmallRanks
