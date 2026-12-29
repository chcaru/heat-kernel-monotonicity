/-
An intrinsic heat kernel from semigroup and ordinary local estimates.
The far bound tolerates an arbitrary positive loss in the exponent.
-/
import PolarHeat.LocalGaussian

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


variable {B D r : ℝ}

lemma twice_small (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 2 * exp (-(r^2/2)/(4*h)) ≤ h^2 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : 0 < r^6/6144))] with h hh hs
  change 0 < h at hh
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp _ (by positivity) 3)
    (sq_nonneg h))
  norm_num [Nat.factorial]
  field_simp
  linarith

namespace Estimates
variable (e : Estimates K a D B r)
include e

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma small : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, r ≤ dist x y →
    |K h x y - amp K a h * bump h x y| ≤ h^2 := by
  have hr := e.radius
  filter_upwards [self_mem_nhdsWithin,twice_small hr,e.upper _ (half_pos (sq_pos_of_pos hr))]
    with h hh hs ht x y hd
  change 0 < h at hh
  have he : exp ((r^2/2-dist x y^2)/(4*h)) ≤ exp (-(r^2/2)/(4*h)) := by
    rw [exp_le_exp,div_le_div_iff_of_pos_right (by positivity)]
    linarith [(sq_le_sq₀ hr.le dist_nonneg).mpr hd]
  refine (abs_sub _ _).trans ((add_le_add ((ht _ _).trans he) ?_).trans
    (by rw [← two_mul];exact hs))
  rw [abs_mul,abs_of_pos (positive ..),amp]
  refine (mul_le_mul_of_nonneg_right (ht a a) (positive ..).le).trans ?_
  rw [bump,← exp_add,← add_div,dist_self]
  simpa [sub_eq_add_neg] using he

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma tail : Tail K := by
  intro δ hd ε he
  have he' := half_pos (sq_pos_of_pos hd)
  filter_upwards [self_mem_nhdsWithin,e.upper _ he',
    (Bridge.exponential_decay he').eventually (gt_mem_nhds he)] with h hh hu hf x y hy
  change 0 < h at hh
  apply le_trans ((le_abs_self _).trans (hu _ _))
  apply le_trans _ hf.le
  rw [exp_le_exp,div_le_div_iff_of_pos_right (by positivity)]
  linarith [(sq_le_sq₀ hd.le dist_nonneg).mpr hy]

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma control (p : Kernel μ K) : ∃ C, 0 < C ∧ Control K (amp K a) C := by
  let c := 8*B*D*exp (B*r^2)^2
  refine ⟨max 1 c,lt_of_lt_of_le one_pos (le_max_left ..),?_⟩
  filter_upwards [e.near p,e.small,self_mem_nhdsWithin] with h hn hf hh x y
  change 0 < h at hh
  have hp := p.pos (2*h) (by positivity) x y
  rcases le_total (dist x y) r with he|he
  · exact (hn x y he).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right _ c) hh.le)
      (le_add_of_nonneg_right hh.le) hp.le (by positivity))
  refine (hf _ _ he).trans ?_
  rw [sq]
  exact mul_le_mul (le_mul_of_one_le_left hh.le (le_max_left ..))
    (le_add_of_nonneg_left hp.le) hh.le (by positivity)

theorem heat [μ.IsOpenPosMeasure] (u : Uniform μ) (p : Kernel μ K) : Heat K := by
  obtain ⟨C,hC,h⟩ := e.control p
  exact u.heat p (h.error p hC u e.tail)

end Estimates
end
end PolarHeat.Walk
