/-
The regular-part identity on a test coefficient sequence at the lower row.
-/
import FirstFoot.MixedConstant

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t c : ℝ} {X b : Coeff}

theorem expanded_conv {F : ℤ → Coeff} (h : Family F) (hb : Summable b) (k : ℤ) :
    HasSum (fun i => conv (F i) b k) (conv (fun j => ∑' i, F i j) b k) := by
  let g := (point.shift (-k)).mass
  have hg : Summable g := (point.shift (-k)).probability.summable
  have hf : Summable (fun j => ∑' i, F i j) := (show Summable _ from h).prod_symm.prod
  have he (a : Coeff) (ha : Summable a) : ct a (conv b g) = conv a b k := by
    rw [← ct_assoc ha hb hg]
    exact ct_single _ _
  have hs := h.ct_sum_left (conv_summable hb hg)
  rw [he _ hf] at hs
  exact hs.congr_fun fun i => (he _ (h.at_label i)).symm

theorem test_relation (hr : OrderedLift m t X) (ht : 0 < t) (hi : Inside X c)
    (hb : Summable b) (hd : Summable (D b)) (hz : b 0 = 0) :
    Relation X c b 0 (conv (logarithm X c) b + D b) := by
  refine ⟨hz,hb,hd,summable_zero,(conv_summable (logarithm_sum hr ht hi) hb).add hd,?_⟩
  intro k
  rw [Pi.add_apply,Pi.zero_apply,sub_zero,add_sub_cancel_right]
  exact expanded_conv (all_sum hr ht hi) hb k

theorem ct_plus {p r s : Coeff} (hp : Summable p) (hr : Summable r) (hs : Summable s) :
    ct p (r+s) = ct p r + ct p s := by
  rw [ct,conv_add hp hr hs,Pi.add_apply]
  rfl

theorem extended_period (hm : 0 < m) (hr : OrderedLift m t X) :
    PeriodRow (m+m+m+m) (t+t+t+t) X := by
  refine ⟨⟨hr.strict,fun i => ?_⟩,by omega⟩
  simp only [Nat.cast_add,← add_assoc,hr.shift]
  ring

theorem regular_test (hm : 0 < m) (hr : OrderedLift m t X) (ht : 0 < t) (hi : Inside X c)
    (hb : Summable b) (hd : Summable (D b)) (hz : b 0 = 0) :
    HasSum (fun i => weight X c b i * (Jets.drift X i - 1))
      ((ct (logarithm X c) (conv (logarithm X c) b) + ct (logarithm X c) (D b))/2) := by
  have hf : Family (tail X c) := all_sum hr ht hi
  have hs := logarithm_sum hr ht hi
  have hg := conv_summable hs hb
  have he := (test_relation hr ht hi hb hd hz).regular
    (extended_period hm hr) (by positivity) hi (Jets.field (hr.summable_odds ht))
    (hf.ct_sum_left summable_zero) (hf.ct_sum_left (hg.add hd))
  change HasSum _ ((ct (logarithm X c) _ - ct (logarithm X c) 0)/2) at he
  have h0 : ct (logarithm X c) 0 = 0 := by simp [ct,conv]
  rwa [h0,sub_zero,ct_plus hs hg hd] at he

end Mixed

end
end HeatKernel.FirstFoot
