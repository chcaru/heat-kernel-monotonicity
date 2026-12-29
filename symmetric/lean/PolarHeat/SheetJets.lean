/-
Sharp estimates on each translated sheet, using only a scalar Gaussian bound for the kernel.
-/
import PolarHeat.JetDecay
import PolarHeat.CoverReduction

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]
    {a : X} {D B r t : ℝ}

open Bridge

omit [FiniteDimensional ℝ V] in
lemma translate_deriv {f : V → ℝ} (hf : ContDiff ℝ 2 f) (c x : V) :
    fderiv ℝ (fun y => f (y-c)) x = fderiv ℝ f (x-c) := by
  have hd := (hf.differentiable (by norm_num) (x-c)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c)
  exact hd.fderiv

omit [FiniteDimensional ℝ V] in
lemma translate_second {f : V → ℝ} (hf : ContDiff ℝ 2 f) (c x v w : V) :
    second (fun y => f (y-c)) x v w = second f (x-c) v w := by
  have h := fixed_second (show ContDiff ℝ 2 (fun y => f (y-c)) from
    hf.comp (contDiff_id.sub contDiff_const)) x v w
  simp only [translate_deriv hf,add_sub_right_comm x _ c] at h
  exact h.unique (fixed_second hf _ v w)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma sheet_rate (h : Walk.Estimates K a D B r)
    {τ : Type} (A : Spectrum V τ) (ha : A.Positive)
    (he : ∀ t, 0 < t → onFlat T K t = A.profile t)
    (c x : V) (l : List V) (e : ℝ) (ε : 0 < e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      |(A.jet l).profile t (x-c)| ≤ exp ((e-2*cost L c x)/(4*t)) := by
  have hb (s : ℝ) (hs : 0 < s) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), A.profile t 0 ≤ exp (s/(4*t)) := by
    filter_upwards [h.upper _ hs,self_mem_nhdsWithin] with t hu ht
    rw [← he _ ht,onFlat,M.center _ _ T.mem]
    simpa using (le_abs_self _).trans (hu T.pole T.pole)
  let d := dist T.pole (T.chart (x-c))^2
  have h₀ (s : ℝ) (hs : 0 < s) : LocalRate A.profile (x-c) (d-s) := by
    have hy : ∀ᶠ y in 𝓝 (x-c), d-s/2 ≤ dist T.pole (T.chart y)^2 :=
      ((continuous_const.dist T.continuous).pow 2).continuousAt
        (le_mem_nhds (show d-s/2 < d from sub_lt_self _ (half_pos hs)))
    filter_upwards [tendsto_fst.eventually (h.upper _ (half_pos hs)),
      tendsto_fst.eventually self_mem_nhdsWithin,tendsto_snd.eventually hy] with z hu ht hz
    rw [← he _ ht,onFlat]
    change 0 < z.1 at ht
    exact (hu _ _).trans (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  have H := A.jet_decay ha hb (show 0 ≤ d from sq_nonneg _) h₀ l e ε
  have H' : Tendsto (fun s : ℝ => (s,x-c)) (𝓝[>] 0) ((𝓝[>] 0) ×ˢ 𝓝 (x-c)) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [H'.eventually H] with t ht
  have hd : -(d-e) = e-2*cost L c x := by
    unfold d cost
    rw [M.distance T.mem]
    ring
  rw [← hd]
  exact ht
end
end PolarHeat
