/-
Sharp sampling from the signs on the negative axis and two radial growth tests.
-/
import FirstFoot.SampleCross

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

open Set

variable {X : ℤ → ℝ} {n : ℕ} {c T : ℝ} {F : ℂ → ℂ}

theorem gap_nonzero (h : Tails X) (hs : StrictMono X) (c : ℝ)
    {x : ℝ} {i : ℤ} (hw : x ∈ Ioo (X (i-1)) (X i)) :
    (canon h c (pt x π)).re ≠ 0 := by
  intro he
  have hz : canon h c (pt x π) = 0 := Complex.ext he (canon_im h _ _)
  obtain ⟨j,k,hj⟩ := no_other h hs c hz
  have hh : x = X j := by
    simpa [turn] using congrArg Complex.re hj
  rcases le_or_gt i j with hl|hl
  · exact hw.2.not_ge (hh.symm ▸ hs.monotone hl)
  have ha := hs.monotone (show j ≤ i-1 by omega)
  exact hw.1.not_ge (hh.symm ▸ ha)

theorem gap_exists (h : Tails X) (hs : StrictMono X) (hd : Differentiable ℂ F)
    (htop : ∀ x, (F (pt x π)).im = 0) (ha : Signs h c F) (i : ℤ) :
    ∃ x, (X (i-1) < x ∧ x < X i) ∧ F (pt x π) = 0 := by
  obtain ⟨x,hx,he⟩ := between (trace_cont h hd c) (sample_up h hd ha (i-1))
    (sample_up h hd ha i) (hs (by omega))
  rw [traceTop,Complex.mul_re,canon_im,zero_mul,sub_zero] at he
  exact ⟨x,hx,Complex.ext ((mul_eq_zero.mp he).resolve_left (gap_nonzero h hs c hx)) (htop x)⟩

theorem initial_sign (h : Tails X) (hs : StrictMono X) (hd : Differentiable ℂ F)
    (htop : ∀ x, (F (pt x π)).im = 0) (ha : Signs h c F) : 0 < (F (pt (X 0) π)).re := by
  have hp : F (pt (X 0) π) ≠ 0 := by
    intro hz
    have hh := ha 0
    simp [hz] at hh
  by_contra! hn
  have hr : (F (pt (X 0) π)).re ≠ 0 := by
    intro he
    exact hp (Complex.ext he (htop _))
  have hq : Continuous (fun x => (F (pt x π)).re) := by
    have := hd.continuous
    unfold pt
    fun_prop
  have he := (hq.continuousAt (x := X 0)).eventually (gt_mem_nhds (lt_of_le_of_ne hn hr))
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨hz,d,hd',hh⟩ := sample_up h hd ha 0
  obtain ⟨x,⟨hx,hx'⟩,hx''⟩ := after hh hd' hz
    (lt_min (hs (by decide : (0:ℤ)<1)) (show X 0 < X 0 + b by linarith))
  have hy := hb' (show dist x (X 0) < b by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx)]
    linarith [(lt_min_iff.mp hx').2])
  rw [traceTop,Complex.mul_re,canon_im,zero_mul,sub_zero] at hx''
  exact hy.not_ge (pos_of_mul_pos_right hx'' (canon_pos h hs hx (lt_min_iff.mp hx').1 c).le).le

/-- It is enough to test growth at the two trisection points and all
of their real-period translates. No second array is part of the data. -/
theorem sampling (hr : OrderedLift n T X) (ht : 0 < T) (hx : Tails X)
    (hd : Differentiable ℂ F) (hp : Rolls F) (hc : Centered c F)
    (ha : ∀ x : ℝ, (F x).im = 0) (hb : ∀ x, (F (pt x π)).im = 0)
    (hs : Signs hx c F) (hg : Growth hx T c F) :
    ∃ U : ℤ → ℝ, Gaps X U ∧ Splits U c F := by
  choose U hu hz using gap_exists hx hr.strict hd hb hs
  have hu' : Gaps X U := hu
  exact ⟨U,hu',identify hr ht hx (hu'.tails hr ht) hu' hd hp hc ha hg hz
    (initial_sign hx hr.strict hd hb hs)⟩

end Sampling

end
end HeatKernel.FirstFoot
