/-
Separating the linear part of the lower-row test leaves exactly the centered cumulative probability.
-/
import FirstFoot.MixedCut

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t c : ℝ} {Y p b : Coeff}

theorem tilt_numerator (p b : Coeff) (y h : ℝ) :
    terms (twist p) (twist b) y =
      twist (numerator p b h) + (h+y) • twist b := by
  funext k
  simp only [terms,Pi.add_apply,Pi.smul_apply,smul_eq_mul,numerator,D,twist]
  ring

theorem numerator_sum (hp : Summable p) (hb : Summable b) (hd : Summable (D b)) (h : ℝ) :
    Summable (numerator p b h) := (hp.add hd).sub (hb.mul_left _)

theorem terms_sum (hp : Summable p) (hb : Summable b) (hd : Summable (D b)) (y : ℝ) :
    Summable (terms (twist p) (twist b) y) := by
  rw [terms,D_twist]
  exact ((twist_sum hp).add (twist_sum hd)).add ((twist_sum hb).mul_left _)

theorem centered_test (hr : OrderedLift m t Y) (hi : Inside Y c) (hp : Summable p)
    (hb : Summable b) (hd : Summable (D b)) (hp0 : p 0 = 1) (hb0 : b 0 = 0)
    (i : ℤ) (y h : ℝ) :
    ct (tail Y c i) (terms (twist p) (twist b) y) =
      extract (exp (c-Y i)) (numerator p b h) - stepOne i +
      (h+y)*ct (tail Y c i) (twist b) := by
  have hs := numerator_sum hp hb hd h
  have hz : numerator p b h 0 = 1 := by simp [numerator,D,hp0,hb0]
  rw [tilt_numerator _ _ y h,ct_plus (tail_sum hr hi i) (twist_sum hs)
    (show Summable ((h+y) • twist b) from (twist_sum hb).mul_left (h+y)),factor_test hr hi hs,hz,mul_one]
  rw [ct,ct,conv_smul]
  rfl

theorem law_tails (p : IntegerLaw) : HasSum (fun j => p.cdf j - stepOne j) (1-p.mean) := by
  refine ((hasSum_ite_eq (0:ℤ) (1:ℝ)).sub p.tails).congr_fun fun j => ?_
  unfold stepOne
  split_ifs <;> first | omega | ring

end Mixed

end
end HeatKernel.FirstFoot
