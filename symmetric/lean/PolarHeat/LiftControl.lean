/-
Gaussian error and tail for the trace, uniformly including ties between shortest lifts.
-/
import PolarHeat.AverageBound
import PolarHeat.IntrinsicHeat

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory Metric

variable {A X : Type} [MetricSpace A] [MetricSpace X] {p : A → X}
    {ι : Type} [Fintype ι] {U : ι → A ≃ᵢ A} {K : ℝ → A → A → ℝ}


namespace FiniteCover
variable (c : FiniteCover p U)

open Walk

variable [CompactSpace A] [Nonempty ι] (k : Canonical K) {a : A} {D B r : ℝ}

omit [CompactSpace A] in
lemma distant (e : Estimates K a D B r) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y, δ ≤ dist x y → |K t x y| ≤ t^2 := by
  filter_upwards [self_mem_nhdsWithin,twice_small hd,e.upper _ (half_pos (sq_pos_of_pos hd))]
    with h hh hs ht x y hy
  change 0 < h at hh
  have he : exp ((δ^2/2-dist x y^2)/(4*h)) ≤ exp (-(δ^2/2)/(4*h)) := by
    rw [exp_le_exp,div_le_div_iff_of_pos_right (by positivity)]
    linarith [(sq_le_sq₀ hd.le dist_nonneg).mpr hy]
  refine ((ht _ _).trans he).trans ?_
  linarith [exp_pos (-(δ^2/2)/(4*h))]

include c k in
theorem control (e : Estimates K a D B r) {C : ℝ} (g : Control K (amp K a) C) :
    Control (c.trace K) (fun t => (Fintype.card ι:ℝ)⁻¹ * amp K a t) (max 1 C) := by
  obtain ⟨δ,hδ,hu⟩ := c.others
  filter_upwards [self_mem_nhdsWithin,g,distant e hδ] with t ht hg hd x y
  change 0 < t at ht
  obtain ⟨x,rfl⟩ := c.onto x
  obtain ⟨y,rfl⟩ := c.onto y
  obtain ⟨j,hj⟩ := c.nearest x y
  have he := hg x (U j y)
  rw [c.value k ht,c.value k (mul_pos two_pos ht),mul_assoc (Fintype.card ι:ℝ)⁻¹]
  refine average_bound ht (fun i => K t x (U i y)) (fun i => K (2*t) x (U i y)) j
    (fun i => (k.1 _ (by positivity) _ _).le) ?_ (fun i hi => hd _ _ (hu _ _ _ hj i hi))
  simpa only [Walk.bump,hj] using he

include c k in
theorem tail (h : Tail K) : Tail (c.trace K) := by
  intro δ hδ ε hε
  filter_upwards [self_mem_nhdsWithin,h δ hδ ε hε] with t ht hs x y hd
  obtain ⟨x,rfl⟩ := c.onto x
  obtain ⟨y,rfl⟩ := c.onto y
  have hu (i : ι) : K t x (U i y) ≤ ε :=
    hs x _ (hd.trans (by simpa only [c.preserve] using c.short x (U i y)))
  rw [c.value k ht]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => hu i)
    (inv_pos.mpr card_pos).le).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ card_pos.ne']

end FiniteCover
end
end PolarHeat
