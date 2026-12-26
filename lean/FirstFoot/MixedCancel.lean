/-
Summing the lower-row tests gives the mixed derivative without differentiating any probability sum.
-/
import FirstFoot.MixedTest

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t c y : ℝ} {Y p b v μ V₀ : Coeff}

def pinning (Y p b μ : Coeff) (c : ℝ) (L : IntegerLaw) :=
  ∀ i, extract (exp (c-Y i)) (numerator p b (μ i)) = L.cdf i

theorem cancellation (hm : 0 < m) (hr : OrderedLift m t Y) (ht : 0 < t) (hi : Inside Y c)
    (hp : Summable p) (hb : Summable b) (hd : Summable (D b)) (hp0 : p 0 = 1) (hb0 : b 0 = 0)
    {L : IntegerLaw} (hc : pinning Y p b μ c L)
    (hs : ∀ i, μ i + y = Jets.drift Y i - 1 + v i/2)
    (hv : HasSum (fun i => v i * ct (tail Y c i) (twist b)) (ct V₀ (twist b))) :
    2*ct (logarithm Y c) (terms (twist p) (twist b) y) +
    (ct (logarithm Y c) (conv (logarithm Y c) (twist b)) + ct (logarithm Y c) (D (twist b))) -
      ct V₀ (twist b) = 2*(1-L.mean) := by
  have hf : Family (tail Y c) := all_sum hr ht hi
  have hz : twist b 0 = 0 := by simp [twist,hb0]
  have hk : Summable (D (twist b)) := by rw [D_twist]; exact twist_sum hd
  have hu := regular_test hm hr ht hi (twist_sum hb) hk hz
  have ha := hf.ct_sum_left (terms_sum hp hb hd y)
  change HasSum _ (ct (logarithm Y c) (terms (twist p) (twist b) y)) at ha
  have hz := ((ha.add hu).sub (hv.div_const 2))
  have he := hz.unique ((law_tails L).congr_fun fun i => by
    rw [centered_test hr hi hp hb hd hp0 hb0 i y (μ i),hc,hs,weight]
    ring)
  linarith only [he]

def transport (Y v : Coeff) (c : ℝ) : Coeff :=
  fun k => ∑' i, v i * tail Y c i k

theorem transport_test (hc : Family (fun i => v i • tail Y c i))
    (hb : Summable b) (hb0 : b 0 = 0) (C : ℝ) :
    HasSum (fun i => v i * ct (tail Y c i) b) (ct (C • point.mass + transport Y v c) b) := by
  have hs : Summable (transport Y v c) := (show Summable _ from hc).prod_symm.prod
  have hc0 : Summable (C • point.mass) := point.probability.summable.mul_left _
  have he : ct b (C • point.mass) = 0 := by
    rw [ct_swap,ct,smul_conv,conv_one,Pi.smul_apply,hb0,smul_zero]
  rw [ct_swap,ct_plus hb hc0 hs,he,zero_add,ct_swap]
  exact (hc.ct_sum_left hb).congr_fun fun i => by rw [ct,ct,smul_conv]; rfl

end Mixed

end
end HeatKernel.FirstFoot
