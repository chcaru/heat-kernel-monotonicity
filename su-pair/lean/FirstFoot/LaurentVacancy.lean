/-
Division by a Bernoulli factor gives the actual single-site vacancy.
-/
import FirstFoot.LaurentCut
import FirstFoot.Vacancy
import FirstFoot.MinorIdentity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}

open IntegerLaw

namespace Laurent

variable {a : ℝ}

theorem bit_forward (ha : 0 < a) (q : IntegerLaw) :
    ((bern ha).plus q).mass = linear a (fun k => 1/(1+a)*q.mass k) := by
  funext k
  refine ((bern ha).plus_sum q k).unique ?_
  have h := bit_eval a (fun j => q.mass (k-j))
  rw [sub_zero] at h
  unfold linear
  rw [show a*(1/(1+a)*q.mass (k-1)) = a/(1+a)*q.mass (k-1) by ring]
  exact h

theorem bit_backward (ha : 0 < a) (q : IntegerLaw) :
    ((bern ha).flip.plus q).mass = linear a⁻¹ (fun k => a/(1+a)*q.mass (k+1)) := by
  funext k
  refine ((bern ha).flip.plus_sum q k).unique ?_
  have h := bit_eval a (fun j => q.mass (k+j))
  rw [add_zero] at h
  rw [linear,sub_add_cancel,show a⁻¹*(a/(1+a)*q.mass k) = 1/(1+a)*q.mass k by
    field_simp,add_comm]
  refine ((Equiv.neg ℤ).hasSum_iff.mpr h).congr_fun fun j => ?_
  simp only [IntegerLaw.flip,bern,Function.comp_apply,Equiv.neg_apply,sub_eq_add_neg]

theorem extract_forward (ha : 0 < a) (q : IntegerLaw) :
    extract a ((bern ha).plus q).mass = 1/(1+a)*q.mass 0 := by
  rw [bit_forward]
  exact extract_linear ha (q.probability.summable.mul_left _)

theorem extract_backward (ha : 0 < a) (q : IntegerLaw) :
    extract a⁻¹ ((bern ha).flip.plus q).mass = a/(1+a)*q.mass 1 := by
  rw [bit_backward]
  have hs : Summable fun k => q.mass (k+1) :=
    (Equiv.addRight (1:ℤ)).summable_iff.mpr q.probability.summable
  simpa using extract_linear (inv_pos.mpr ha) (hs.mul_left (a/(1+a)))

theorem remove_extract {u v : ℕ → IntegerLaw} (hu : Active u) (hv : Active v)
    (q : IntegerLaw) (y : ℝ) (i : ℤ) :
    extract y ((hu.plus hv).law.plus q).mass =
      extract y ((joinTails u v i).plus (q.plus (hu.rest hv i))).mass := by
  rw [hu.remove hv i,plus_assoc,plus_swap (hu.rest hv i) q]

theorem vacancy_extract {m : ℕ} {Y : ℤ → ℝ} {T : ℝ} (hr : OrderedLift m T Y)
    (ht : 0 < T) (c : ℝ) (q : IntegerLaw) (j : ℤ) :
    extract (exp (c-Y j)) ((hr.bits ht c).plus q).mass = hr.emptyMass ht c q j := by
  rw [OrderedLift.bits,remove_extract _ _ _ _ j,OrderedLift.emptyMass]
  revert j
  apply cases_label
  · intro i
    rw [join_pos,join_pos]
    exact extract_forward (exp_pos (rightArg Y c i)) _
  intro i
  rw [join_neg,join_neg,← neg_sub (Y (-(i:ℤ))) c,exp_neg]
  exact extract_backward (exp_pos (leftArg Y c i)) _

theorem minor_extract {n m r : ℕ} {T : ℝ} (M : Motion n (slot+1)) (Y : Trajectory m)
    (Z : Trajectory r) (ht : 0 < T) (a : ℝ) (j : ℤ) :
    extract (exp (M.first T-Y.X T j)) (M.Q Y Z ht a) =
      M.eta Y Z ht a * M.emptyAt Y Z ht j := by
  let q := M.triple Y Z ht
  have he : q.total = q.H.plus (q.V.plus q.R) := by
    rw [TripleLaw.total,plus_swap,plus_assoc]
  have hv : extract (exp (M.first T-Y.X T j)) q.total.mass =
      (Y.row T ht).emptyMass ht (M.first T) (q.V.plus q.R) j := by
    rw [he]
    exact vacancy_extract (Y.row T ht) ht (M.first T) (q.V.plus q.R) j
  rw [Motion.Q,extract_smul,hv,Motion.eta,Motion.emptyAt,OrderedLift.emptyAt]
  change _ = a*q.prob * (_ / (q.H.hit (q.V.plus q.R)))
  rw [q.hitH]
  have hp := q.pos
  field_simp
  rfl
end Laurent

end
end HeatKernel.FirstFoot
