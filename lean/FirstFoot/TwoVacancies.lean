/-
The CDF comparison after exposing two linear factors.
-/
import FirstFoot.LaurentVacancy
import FirstFoot.FullSupport
import FirstFoot.TwoFactors

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def LinearFactor (p : IntegerLaw) (y : ℝ) :=
  ∃ (a : ℝ) (s : ℤ), 0 < a ∧ ∀ q : IntegerLaw,
    (p.plus q).mass = linear y (fun k => a*q.mass (k+s))

theorem factor_forward {y : ℝ} (hy : 0 < y) : LinearFactor (bern hy) y := by
  refine ⟨1/(1+y),0,by positivity,fun q => ?_⟩
  simpa using bit_forward hy q

theorem factor_backward {y : ℝ} (hy : 0 < y) : LinearFactor (bern hy).flip y⁻¹ :=
  ⟨y/(1+y),1,by positivity,bit_backward hy⟩

theorem two_extract {u v : IntegerLaw} {y z : ℝ}
    (hy : 0 < y) (hz : 0 < z) (hzy : z < y)
    (hu : LinearFactor u y) (hv : LinearFactor v z)
    {q : IntegerLaw} (hq : Full q) :
    extract y (u.plus (v.plus q)).mass < extract z (u.plus (v.plus q)).mass := by
  obtain ⟨a,s,ha,hu⟩ := hu
  obtain ⟨b,t,hb,hv⟩ := hv
  have h₁ : extract y (u.plus (v.plus q)).mass = a*(v.plus q).mass s := by
    rw [hu,extract_linear hy,zero_add]
    exact ((Equiv.addRight s).summable_iff.mpr (v.plus q).probability.summable).mul_left a
  have h₂ : extract z (u.plus (v.plus q)).mass = b*(u.plus q).mass t := by
    rw [plus_left_comm,hv,extract_linear hz,zero_add]
    exact ((Equiv.addRight t).summable_iff.mpr (u.plus q).probability.summable).mul_left b
  rw [h₁,h₂,hv,hu,linear,linear,show t+s = s+t by ring,show t-1+s = s-1+t by ring]
  have hp := mul_pos (mul_pos ha hb) (mul_pos (sub_pos.mpr hzy) (hq (s-1+t)))
  linarith only [hp]

theorem ordered_extract {m : ℕ} {T : ℝ} {Y : ℤ → ℝ} (hr : OrderedLift m T Y)
    (ht : 0 < T) (c : ℝ) {q : IntegerLaw} (hq : Full q) :
    StrictMono fun j => extract (exp (c-Y j)) ((hr.bits ht c).plus q).mass := by
  let u := fun j => bern (exp_pos (rightArg Y c j))
  let v := fun j => (bern (exp_pos (leftArg Y c j))).flip
  have hu : Active u := OrderedLift.active_bern (hr.right_sum ht c)
  have hv : Active v := (OrderedLift.active_bern (hr.left_sum ht c)).flip
  have hf (k : ℤ) : LinearFactor (joinTails u v k) (exp (c-Y k)) := by
    revert k
    apply cases_label
    · intro j
      rw [join_pos]
      exact factor_forward (exp_pos _)
    intro j
    rw [join_neg,← neg_sub (Y (-(j:ℤ))) c,exp_neg]
    exact factor_backward (exp_pos _)
  intro i j hij
  obtain ⟨p,hp⟩ := hu.two_labels hv hij.ne
  have he : hr.bits ht c = (joinTails u v i).plus ((joinTails u v j).plus p) := hp
  dsimp only
  rw [he,plus_assoc,plus_assoc]
  exact two_extract (exp_pos _) (exp_pos _) (exp_lt_exp.mpr (sub_lt_sub_left (hr.strict hij) _))
    (hf i) (hf j) (hq.left p)
end Laurent

end
end HeatKernel.FirstFoot
