/-
Projection signs in heat time. A positive scalar depending only on time
can even be discontinuous, since the spatial derivative removes it first.
-/
import FirstFoot.OpenClassification

open Real Filter SignType
open scoped Topology

namespace HeatKernel.FirstFoot.PhysicalTime
noncomputable section

variable {m j : ℕ} {t : ℝ} {C : ℝ → ℝ}

theorem inverse_pos (ht : 0 < t) : 0 < π^2 / t := by positivity

theorem slope_eq (hj : 0 < j) (hm : j < m) (ht : 0 < t) (hc : 0 < C t) :
    deriv (fun y => log (C t * Mixed.indexedProfile m j (π^2/t) y)) ((j:ℝ)/m) =
    deriv (fun y => log (Mixed.indexedProfile m j (π^2/t) y)) ((j:ℝ)/m) := by
  have h := projection_uncorrected hj hm (inverse_pos ht)
  rw [h.deriv]
  refine HasDerivAt.deriv ((h.const_add (log (C t))).congr_of_eventuallyEq ?_)
  obtain ⟨h₀,h₁⟩ := projection_inside hj hm
  filter_upwards [Ioo_mem_nhds h₀ h₁] with y hy
  exact log_mul hc.ne' (Mixed.indexed_pos j (hj.trans hm) (inverse_pos ht) hy.1 hy.2).ne'

theorem projection (hj : 0 < j) (hm : j < m) (ht : 0 < t)
    (hc : ∀ s, 0 < s → 0 < C s) :
    let q := projectionLaw hj hm (inverse_pos ht)
    let S := fun s => deriv (fun y => log (C s * Mixed.indexedProfile m j (π^2/s) y)) ((j:ℝ)/m)
    HasDerivAt S (2*π^2/t^2*(j-q.mean)) t ∧
      sign (S t) = sign (2*(j:ℝ)-m) ∧ sign (deriv S t) = sign ((m:ℝ)-2*j) := by
  intro q S
  obtain ⟨_,hr,hs,hv,_⟩ := projection_classification hj hm (inverse_pos ht)
  have hi := (hasDerivAt_const t (π^2)).fun_div (hasDerivAt_id' t) ht.ne'
  have hd : HasDerivAt S (2*π^2/t^2*(j-q.mean)) t := by
    refine ((hr.comp t hi).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds ht] with s hu
      exact slope_eq hj hm hu (hc s hu)
    dsimp only [q]
    ring
  refine ⟨hd,(congrArg sign (slope_eq hj hm ht (hc t ht))).trans hv,?_⟩
  rw [hd.deriv,sign_mul,sign_pos (by positivity : 0 < 2*π^2/t^2),one_mul,
    ← neg_sub q.mean,← neg_sub (2*(j:ℝ)),Left.sign_neg,Left.sign_neg]
  exact congrArg Neg.neg hs

end
end HeatKernel.FirstFoot.PhysicalTime
