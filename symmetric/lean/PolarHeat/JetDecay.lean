/-
Sharp Gaussian rates for every finite spatial derivative from the scalar estimate and positive spectrum.
-/
import PolarHeat.AbsoluteTrace

open Finset Real Filter
open scoped Topology ContDiff

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open Metric PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    {x : V} {a b c t u : ℝ} {F G H : ℝ → V → ℝ}

namespace Spectrum
variable (D : Spectrum V ι) [FiniteDimensional ℝ V]

lemma subexp_trace (h : D.Positive)
    (hb : ∀ e : ℝ, 0 < e → ∀ᶠ t in 𝓝[>] (0:ℝ), D.profile t 0 ≤ exp (e/(4*t)))
    (l : List V) (e : ℝ) (he : 0 < e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (D.jet l).envelope t ≤ exp (e/(4*t)) := by
  induction l generalizing e with
  | nil =>
    filter_upwards [hb _ he,self_mem_nhdsWithin] with t hu ht
    rwa [jet,D.envelope_eq h ht]
  | cons v l ih =>
    have hh := (slopeBound_zero (half_pos he)).mul_const ‖v‖
    rw [zero_mul] at hh
    filter_upwards [shrink_time.eventually (ih (e/4) (by positivity)),
      hh.eventually (gt_mem_nhds one_pos),self_mem_nhdsWithin] with t ht hv hp
    change 0 < t at hp
    rw [jet]
    refine ((D.jet l).envelope_step hp v).trans ?_
    refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ (1+2/t)*‖v‖ by positivity)).trans ?_
    rw [← div_le_one (exp_pos _),mul_div_assoc,← exp_sub,
      show e/4/(4*(t/2))-e/(4*t) = -(e/2)/(4*t) by field_simp;ring]
    unfold slopeBound at hv
    linarith

lemma jet_decay (h : D.Positive)
    (hb : ∀ e : ℝ, 0 < e → ∀ᶠ t in 𝓝[>] (0:ℝ), D.profile t 0 ≤ exp (e/(4*t)))
    (hc : 0 ≤ c) (h0 : ∀ e : ℝ, 0 < e → LocalRate D.profile x (c-e))
    (l : List V) (e : ℝ) (he : 0 < e) : LocalRate (D.jet l).profile x (c-e) := by
  have hj (m : List V) (ε : ℝ) (hε : 0 < ε) : LocalRate (D.jet m).profile x (-ε) := by
    filter_upwards [tendsto_fst.eventually (D.subexp_trace h hb m ε hε),
      tendsto_fst.eventually self_mem_nhdsWithin] with p h₁ h₂
    rw [neg_neg]
    exact ((D.jet m).below_trace h₂ p.2).trans h₁
  rcases hc.eq_or_lt with rfl|hp
  · rw [zero_sub];exact hj _ _ he
  exact D.sharp hp h0 hj l e he

end Spectrum
end
end PolarHeat
