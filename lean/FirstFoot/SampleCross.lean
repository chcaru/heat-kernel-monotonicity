/-
The sample signs make the product cross upwards at both ends of each gap.
-/
import FirstFoot.SampleIdentify

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

open Set

variable {f : ℝ → ℝ} {a b d : ℝ}

theorem after (h : HasDerivAt f d a) (hd : 0 < d) (ha : f a = 0) (hab : a < b) :
    ∃ x ∈ Ioo a b, 0 < f x := by
  have hp := h.tendsto_slope_zero_right.eventually (lt_mem_nhds hd)
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, t < b-a :=
    (gt_mem_nhds (sub_pos.mpr hab)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',ht''⟩ := (hm.and (hl.and hp)).exists
  simp only [smul_eq_mul,ha,sub_zero] at ht''
  exact ⟨a+t,⟨by linarith,by linarith⟩,pos_of_mul_pos_right ht'' (inv_pos.mpr ht).le⟩

theorem before (h : HasDerivAt f d b) (hd : 0 < d) (hb : f b = 0) (hab : a < b) :
    ∃ x ∈ Ioo a b, f x < 0 := by
  have hp := h.tendsto_slope_zero_left.eventually (lt_mem_nhds hd)
  have hm : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  have hl : ∀ᶠ t : ℝ in 𝓝[<] 0, a-b < t :=
    (lt_mem_nhds (sub_neg.mpr hab)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',ht''⟩ := (hm.and (hl.and hp)).exists
  simp only [smul_eq_mul,hb,sub_zero] at ht''
  exact ⟨b+t,⟨by linarith,by linarith⟩,neg_of_mul_pos_right ht'' (inv_nonpos.mpr ht.le)⟩

def Up (f : ℝ → ℝ) (x : ℝ) := f x = 0 ∧ ∃ v, 0 < v ∧ HasDerivAt f v x

theorem between (hf : Continuous f) (ha : Up f a) (hb : Up f b) (hab : a < b) :
    ∃ u ∈ Ioo a b, f u = 0 := by
  obtain ⟨ha,d,hd,hf'⟩ := ha
  obtain ⟨hb,e,he,hg'⟩ := hb
  obtain ⟨x,⟨hx,hx'⟩,hp⟩ := after hf' hd ha hab
  obtain ⟨y,⟨hy,hy'⟩,hn⟩ := before hg' he hb hx'
  obtain ⟨u,⟨hu,hu'⟩,hz⟩ := intermediate_value_Ioo' hy.le hf.continuousOn
    (show (0:ℝ) ∈ Ioo (f y) (f x) from ⟨hn,hp⟩)
  exact ⟨u,⟨hx.trans hu,hu'.trans hy'⟩,hz⟩

variable {X : ℤ → ℝ} {c : ℝ} {F : ℂ → ℂ}

def traceTop (h : Tails X) (c : ℝ) (F : ℂ → ℂ) (x : ℝ) :=
  (canon h c (pt x π) * F (pt x π)).re

def Signs (h : Tails X) (c : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ i, 0 < (deriv (canon h c) (pt (X i) π) * F (pt (X i) π)).re

theorem sample_up (h : Tails X) (hd : Differentiable ℂ F) (hs : Signs h c F) (i : ℤ) :
    Up (traceTop h c F) (X i) := by
  refine ⟨by simp [traceTop,vanishes],_,hs i,?_⟩
  have hh := (canon_entire h c (pt (X i) π)).hasDerivAt.mul (hd (pt (X i) π)).hasDerivAt
  rw [vanishes,zero_mul,add_zero] at hh
  exact (hh.comp_add_const (X i:ℂ) ((π:ℂ)*Complex.I)).real_of_complex

theorem trace_cont (h : Tails X) (hd : Differentiable ℂ F) (c : ℝ) :
    Continuous (traceTop h c F) := by
  have hh := (canon_entire h c).continuous
  have hf := hd.continuous
  unfold traceTop pt
  fun_prop

end Sampling

end
end HeatKernel.FirstFoot
