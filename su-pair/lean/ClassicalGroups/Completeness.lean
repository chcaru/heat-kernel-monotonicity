/-
The first completeness relation. Contracting two entries of a real
orthonormal Lie basis yields transpose minus identity.
-/
import ClassicalGroups.LieMetric

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

open InnerProductSpace

namespace Axes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Anti E} {X : ι → Op E}
variable (h : Axes T X)

include h

theorem contract_real {A : Op E} (ha : T.twist A = A) :
    ∑ i, tr (X i * A) • X i = T.dual A - A := by
  have hm : T.dual A - A ∈ T.lie := by
    rw [Anti.dual_def]
    exact ⟨by simp [ha],by simp [ha]⟩
  calc
    _ = ∑ i, traceForm (X i) (T.dual A - A) • X i := by
      refine sum_congr rfl fun i _ => ?_
      have hr := Anti.tr_real (show T.twist (X i * A) = _ by simp [h.tangent i |>.2,ha])
      have he : tr (X i * T.dual A) = -tr (X i * A) := by
        rw [← T.tr_dual (X i * T.dual A),T.dual_mul,T.dual_dual,Anti.skew_dual (h.tangent _),
          mul_neg,map_neg,tr_mul]
      rw [traceForm_skew (h.tangent _),mul_sub,map_sub,he]
      have hc : -( (-tr (X i * A) - tr (X i * A)).re) / 2 = (tr (X i * A)).re := by
        simp only [Complex.sub_re,Complex.neg_re]
        ring
      rw [hc,← Complex.coe_smul,Complex.conj_eq_iff_re.mp hr]
    _ = _ := h.complete _ hm

omit h in
def contract (X : ι → Op E) : Op E →ₗ[ℂ] Op E where
  toFun A := ∑ i, tr (X i * A) • X i
  map_add' A B := by simp [mul_add,add_smul,sum_add_distrib]
  map_smul' c A := by simp [smul_sum,smul_smul]

theorem contract_all (A : Op E) : ∑ i, tr (X i * A) • X i = T.dual A - A := by
  let L := contract X - T.dual + LinearMap.id
  have hv (B : Op E) (hb : T.twist B = B) : L B = 0 := by
    change (∑ i, tr (X i * B) • X i) - T.dual B + B = _
    rw [h.contract_real hb]
    abel
  have hr := hv (A + T.twist A) (by simp [add_comm])
  have hi := hv (Complex.I • (A - T.twist A)) (by simp [neg_smul,← smul_neg])
  rw [map_add] at hr
  rw [map_smul,map_sub,smul_eq_zero] at hi
  have he := sub_eq_zero.mp (hi.resolve_left Complex.I_ne_zero)
  rw [← he,← two_smul ℂ,smul_eq_zero] at hr
  have hu : (∑ i, tr (X i * A) • X i) - T.dual A + A = 0 := hr.resolve_left (by norm_num)
  exact sub_eq_zero.mp (by rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact hu)
end Axes

end Polar
end
end HeatKernel.ClassicalGroups
