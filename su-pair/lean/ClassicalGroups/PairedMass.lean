/-
The two-sided finite coefficient recurrence for the winding law.
-/
import ClassicalGroups.OddsSpeed

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Middle
noncomputable section

open ThetaRows Winding RayCount

variable {n : ℕ} {T t : ℝ} {z : ℂ}


open IntegerLaw

theorem forward (p : IntegerLaw) {a : ℝ} (ha : 0 < a) (j : ℤ) :
    (p.plus (bern ha)).mass j = (p.mass j + a*p.mass (j-1))/(1+a) := by
  rw [plus_comm]
  refine (bit_eval a (fun i => p.mass (j-i))).tsum_eq.trans ?_
  simp only [sub_zero]
  ring

theorem backward (p : IntegerLaw) {a : ℝ} (ha : 0 < a) (j : ℤ) :
    (p.plus (bern ha).flip).mass j = (p.mass j + a*p.mass (j+1))/(1+a) := by
  rw [plus_comm]
  change ∑' i : ℤ, bit a (-i) * p.mass (j-i) = _
  rw [← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply,neg_neg,sub_neg_eq_add]
  refine (bit_eval a (fun i => p.mass (j+i))).tsum_eq.trans ?_
  simp only [add_zero]
  ring

namespace Travel

variable (a : Travel n)

def price (t : ℝ) (i : ℕ) := exp (-a.path.X t i)

def odds (t : ℝ) (i : ℕ) := if i%2=0 then a.price t (i/2) else (a.price t (i/2))⁻¹

def freq (ht : 0 < T) (m : ℕ) (j : ℤ) := (RayCount.trunc (a.row ht).labels 0 m).mass j

theorem price_pos (t : ℝ) (i : ℕ) : 0 < a.price t i := exp_pos _

theorem pair_mass (ht : 0 < T) (m : ℕ) (j : ℤ) :
    a.freq ht (m+1) j =
      ((1+a.price T m^2) * a.freq ht m j +
        a.price T m * (a.freq ht m (j-1) + a.freq ht m (j+1))) / (1+a.price T m)^2 := by
  let R := a.row ht
  unfold freq RayCount.trunc
  rw [partialLaw.eq_2,R.pair_id,← plus_assoc,backward,forward,forward]
  rw [add_sub_cancel_right]
  change _ = ((1+R.α m^2) * _ + R.α m * (_+_)) / (1+R.α m)^2
  have h := (R.alpha_range m).1
  field_simp
  ring

theorem symmetric (ht : 0 < T) (m : ℕ) (j : ℤ) : a.freq ht m (-j) = a.freq ht m j := by
  induction m generalizing j with
  | zero => simp [freq,RayCount.trunc,partialLaw,point]
  | succ m ih =>
    rw [a.pair_mass,a.pair_mass,ih,show -j-1 = -(j+1) by ring,ih,
      show -j+1 = -(j-1) by ring,ih,add_comm (a.freq ht m (j+1))]

end Travel
end
end HeatKernel.FirstFoot.Middle
