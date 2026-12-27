/-
Holomorphic division at an arbitrary collection of simple zeros.
-/
import FirstFoot.SampleSimple
import Mathlib.Analysis.Complex.RemovableSingularity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

def quotient (F G : ℂ → ℂ) (z : ℂ) :=
  if G z = 0 then deriv F z / deriv G z else F z / G z

variable {F G : ℂ → ℂ}

theorem quotient_mul (h : ∀ z, G z = 0 → F z = 0) (z : ℂ) :
    quotient F G z * G z = F z := by
  unfold quotient
  split
  next hz => rw [hz,mul_zero,h _ hz]
  next hz => exact div_mul_cancel₀ _ hz

theorem quotient_entire (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (hs : Simple G) (h : ∀ z, G z = 0 → F z = 0) : Differentiable ℂ (quotient F G) := by
  intro z
  by_cases hz : G z = 0
  · have ds {f : ℂ → ℂ} (hh : Differentiable ℂ f) : Differentiable ℂ (dslope f z) :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hh.differentiableOn)
    have hd := ds hg z
    have hp : dslope G z z ≠ 0 := by rw [dslope_same]; exact hs z hz
    refine ((ds hf z).div hd hp).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually_ne hp] with w hw
    rw [quotient,Pi.div_apply]
    rcases eq_or_ne w z with he|he
    · rw [he,if_pos hz,dslope_same,dslope_same]
    rw [dslope_of_ne G he,slope_def_field,hz,sub_zero] at hw
    have hne : G w ≠ 0 := by
      intro he'
      exact hw (by rw [he',zero_div])
    rw [if_neg hne,dslope_of_ne F he,dslope_of_ne G he,slope_def_field,slope_def_field,
      hz,h z hz,sub_zero,sub_zero]
    field_simp
  refine ((hf z).div (hg z) hz).congr_of_eventuallyEq ?_
  filter_upwards [(hg z).continuousAt.eventually_ne hz] with w hw
  rw [quotient,if_neg hw,Pi.div_apply]

theorem quotient_rolls (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (hf' : Rolls F) (hg' : Rolls G) : Rolls (quotient F G) := by
  intro z k
  rw [quotient,quotient,hf' z k,hg' z k,hf'.deriv hf z k,hg'.deriv hg z k]

theorem divide_product {U : ℤ → ℝ} (h : Tails U) (hs : StrictMono U) (c : ℝ)
    (hf : Differentiable ℂ F) (hr : Rolls F) (hz : ∀ i, F (pt (U i) π) = 0) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ Rolls R ∧ ∀ z, R z * canon h c z = F z := by
  have he (z : ℂ) (ha : canon h c z = 0) : F z = 0 := by
    obtain ⟨i,k,rfl⟩ := no_other h hs c ha
    rw [hr _ k,hz]
  exact ⟨_,quotient_entire hf (canon_entire h c) (canon_simple h hs c) he,
    quotient_rolls hf (canon_entire h c) hr (rolls_series _ _),quotient_mul he⟩

end Sampling

end
end HeatKernel.FirstFoot
