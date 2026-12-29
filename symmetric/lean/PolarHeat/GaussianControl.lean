/-
After integrating an unnormalized short-time estimate, the unknown
amplitude disappears. The normalized error is then first order.
-/
import PolarHeat.WalkLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


def Control (K : ℝ → X → X → ℝ) (A : ℝ → ℝ) (C : ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, |K h x y - A h * bump h x y| ≤
    C*h * (K (2*h) x y + h)

lemma weighted_row {B D : ℝ} (k : Row μ f) :
    Integrable (fun x => B * (f x + D)) μ ∧
    (∫ x, B * (f x + D) ∂μ) = B * (1+D) := by
  refine ⟨((int k.regular μ).add (integrable_const _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (int k.regular μ) (integrable_const _),k.unit,
    integral_const,probReal_univ,one_smul]

variable {A : ℝ → ℝ}

lemma Control.normalize (d : Control K A C) (p : Kernel μ K) (hc : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, |1 - A h * volumeAt μ h x| ≤ C*h*2 := by
  filter_upwards [d,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with h hv hh hh' x
  change 0 < h at hh
  obtain ⟨hi,he⟩ := weighted_row (B := C*h) (D := h) (p.row (by positivity : 0 < 2*h) x)
  have hf := int (p.row hh x).regular μ
  have hg := (int (bump_row h x) μ).const_mul (A h)
  rw [← p.unit h hh x,volumeAt,← integral_const_mul,← integral_sub hf hg,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hf.sub hg).norm hi (fun y => ?_)).trans ?_
  swap
  · rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change ‖K h x y - A h * bump h x y‖ ≤ _
  rw [Real.norm_eq_abs]
  exact hv x y

lemma Control.bound [μ.IsOpenPosMeasure] (d : Control K A C) (p : Kernel μ K) (hc : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, |K h x y - density μ h x y| ≤
      C*h*(K (2*h) x y+h) + C*h*2*density μ h x y := by
  filter_upwards [d,d.normalize p hc] with h he hf x y
  refine (abs_sub_le _ (A h * bump h x y) _).trans (add_le_add (he x y) ?_)
  have hx : density μ h x y * volumeAt μ h x = bump h x y := div_mul_cancel₀ _ (volume_pos _ _ _).ne'
  rw [abs_sub_comm,show density μ h x y - A h * bump h x y =
    (1-A h*volumeAt μ h x)*density μ h x y by rw [← hx];ring,
    abs_mul,abs_of_pos (density_pos _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (hf x) (density_pos _ _ _ _).le

def Tail (K : ℝ → X → X → ℝ) :=
  ∀ δ, 0 < δ → ∀ ε, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ x y, δ ≤ dist x y → K t x y ≤ ε

lemma twice_time : Tendsto (fun h : ℝ => 2*h) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi (0:ℝ)) ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).const_mul (2:ℝ))),?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact show 0 < (2:ℝ)*t from mul_pos two_pos ht

theorem Control.error [μ.IsOpenPosMeasure] (d : Control K A C)
    (p : Kernel μ K) (hc : 0 < C) (u : Uniform μ) (hT : Tail K) : Error μ K (4*C) := by
  refine ⟨by positivity,?_,?_⟩
  · filter_upwards [d.bound p hc,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with h hv hh hl x
    change 0 < h at hh
    obtain ⟨hi,he⟩ := weighted_row (B := C*h) (D := h) (p.row (by positivity : 0 < 2*h) x)
    have hj := (int (row μ h x) μ).const_mul (C*h*2)
    have hf : Integrable (fun y => |K h x y - density μ h x y|) μ :=
      int (((p.row hh x).regular.sub (row μ h x)).abs) μ
    refine (integral_mono hf (hi.add hj) (hv x)).trans ?_
    rw [integral_add' hi hj,he,integral_const_mul,mass]
    nlinarith [mul_le_mul_of_nonneg_left hl.le (mul_pos hc hh).le]
  intro δ hδ ε he
  have ht : 0 < ε/(4*C) := by positivity
  filter_upwards [d.bound p hc,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),
    twice_time.eventually (hT δ hδ _ ht),u.tail hδ ht] with h hv hh hh' hp hd x y hy
  change 0 < h at hh
  apply le_trans (hv x y)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (hp _ _ hy) hh'.le) (by positivity : 0 ≤ C*h))
    (mul_le_mul_of_nonneg_left (hd _ _ hy) (by positivity)))
  exact le_of_eq (by field_simp;ring)
end
end PolarHeat.Walk
