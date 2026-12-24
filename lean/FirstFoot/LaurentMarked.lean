/-
Summation of the single-factor logarithmic derivatives in a product.
-/
import FirstFoot.LaurentTwist
import FirstFoot.LaurentFamily

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

theorem mark_all {u v : ℕ → IntegerLaw} (hu : Active u) (hv : Active v)
    {F : ℤ → ℤ → ℝ} (hf : ∀ i, Summable (F i)) {s : ℝ}
    (hD : ∀ i, conv (F i) (joinTails u v i).mass = s • D (joinTails u v i).mass)
    (q : IntegerLaw) :
    HasSum (fun i => ct (F i) (((hu.plus hv).law).plus q).mass)
      (s * (hu.plus hv).law.restricted q) := by
  refine ((hu.marked_sum hv q).mul_left s).congr_fun fun i => ?_
  have hj := (joinTails u v i).probability.summable
  have hs := (q.plus (hu.rest hv i)).probability.summable
  rw [hu.remove hv i,plus_assoc,plus_swap (hu.rest hv i) q]
  change ct (F i) (conv (joinTails u v i).mass (q.plus (hu.rest hv i)).mass) = _
  rw [← ct_assoc (hf i) hj hs,hD,ct,smul_conv,Pi.smul_apply,smul_eq_mul]
  exact congrArg (s*·) (ct_restricted _ _)

variable {n : ℕ} {T c : ℝ} {X : ℤ → ℝ}

theorem forward_label (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c)
    (q : IntegerLaw) :
    HasSum (fun i => ct (tail X c i) ((hr.poles ht hi).plus q).mass)
      ((hr.poles ht hi).restricted q) := by
  rw [← one_mul ((hr.poles ht hi).restricted q)]
  refine mark_all (hr.forward ht hi) (hr.backward ht hi).flip (tail_sum hr hi) ?_ q
  intro i
  rw [one_smul]
  revert i
  apply cases_label
  · intro j
    rw [join_pos,tail,if_neg (by omega),odds,if_neg (by omega)]
    exact geom_label (hr.right_geo hi j)
  intro j
  rw [join_neg,tail,if_pos (by omega),odds,if_pos (by omega)]
  exact geom_rev_label (hr.left_geo hi j)

theorem backward_label (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c)
    (q : IntegerLaw) :
    HasSum (fun i => ct (twist (tail X c i)) ((hr.bits ht c).plus q).mass)
      (-1 * (hr.bits ht c).restricted q) := by
  refine mark_all (OrderedLift.active_bern (hr.right_sum ht c)) (OrderedLift.active_bern (hr.left_sum ht c)).flip
    (fun i => twist_sum (tail_sum hr hi i)) ?_ q
  intro i
  rw [neg_one_smul]
  revert i
  apply cases_label
  · intro j
    rw [join_pos,tail,if_neg (by omega),odds,if_neg (by omega),twist_powers]
    exact bern_label (exp_pos (rightArg X c j))
  intro j
  rw [join_neg,tail,if_pos (by omega),odds,if_pos (by omega),twist_back]
  exact bern_rev_label (exp_pos (leftArg X c j))

/-- A signed series at the negative tilt with constant term one. -/
def base (p : IntegerLaw) : ℤ → ℝ := (p.mass 0)⁻¹ • twist p.mass

theorem base_sum (p : IntegerLaw) : Summable (base p) :=
  (twist_sum p.probability.summable).mul_left _

theorem base_zero {p : IntegerLaw} (hp : 0 < p.mass 0) : base p 0 = 1 := by
  simp [base,twist,hp.ne']

theorem base_center (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    HasSum (fun i => ct (tail X c i) (base (hr.bits ht c))) 0 := by
  have h := backward_label hr ht hi point
  have hz (p : IntegerLaw) : p.restricted point = 0 := by
    rw [restricted_flip,restricted_point,neg_zero]
  simp only [plus_point,hz,mul_zero] at h
  have he := h.mul_left ((hr.bits ht c).mass 0)⁻¹
  rw [mul_zero] at he
  refine he.congr_fun fun i => ?_
  rw [base,ct,conv_smul,Pi.smul_apply,smul_eq_mul,← ct_twist]
  rfl
end Laurent

end
end HeatKernel.FirstFoot
