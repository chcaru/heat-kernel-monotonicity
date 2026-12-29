/-
A local one-step estimate. First-order total-variation error with
smaller tails suffices on an equicontinuous family.
-/
import PolarHeat.WalkKernel

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


structure Row (μ : Measure X) (f : X → ℝ) : Prop where
  regular : Continuous f
  pos : ∀ x, 0 ≤ f x
  unit : ∫ x, f x ∂μ = 1

def act (μ : Measure X) (k f : X → ℝ) := ∫ x,k x * f x ∂μ

lemma Row.int_mul (k : Row μ f) (hg : Continuous g) :
    Integrable (fun x => f x * g x) μ := int (k.regular.mul hg) μ

lemma Row.center (k : Row μ f) (hg : Continuous g) (c : ℝ) :
    act μ f g - c = ∫ x, f x * (g x-c) ∂μ := by
  simp only [mul_sub,integral_sub (k.int_mul hg) ((int k.regular μ).mul_const c),
    integral_mul_const,k.unit,one_mul,act]

lemma density_row [μ.IsOpenPosMeasure] (h : ℝ) (x : X) :
    Row μ (density μ h x) := ⟨row μ h x,fun y => (density_pos μ h x y).le,mass μ h x⟩

structure Error (μ : Measure X) (K : ℝ → X → X → ℝ) (C : ℝ) : Prop where
  positive : 0 < C
  total : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x,
    (∫ y, |K h x y - density μ h x y| ∂μ) ≤ C*h
  far : ∀ δ, 0 < δ → ∀ ε, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ x y, δ ≤ dist x y → |K h x y - density μ h x y| ≤ ε*h

variable {r δ : ℝ} {p : X → ℝ}

lemma action_diff (k : Row μ f) (l : Row μ g) (hp : Continuous p)
    {A B c : ℝ} (hA : 0 ≤ A) (h₁ : (∫ x, |f x - g x| ∂μ) ≤ r)
    (h₂ : ∀ x, |f x - g x| * |p x-c| ≤ A*|f x - g x| + B) :
    |act μ f p - act μ g p| ≤ A*r + B := by
  have hv : Continuous (fun x => p x-c) := hp.sub continuous_const
  have hd : Integrable (fun x => |f x-g x|) μ := int (f := fun x => |f x-g x|)
    ((k.regular.sub l.regular).abs) μ
  rw [← sub_sub_sub_cancel_right _ _ c,k.center hp,l.center hp,
    ← integral_sub (k.int_mul hv) (l.int_mul hv),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, A*|f x-g x| + B ∂μ := by
      apply integral_mono ((k.int_mul hv).sub (l.int_mul hv)).norm
        ((hd.const_mul A).add (integrable_const B))
      intro x
      simpa only [Pi.sub_apply,← sub_mul,Real.norm_eq_abs,abs_mul] using! h₂ x
    _ ≤ _ := by
      rw [integral_add (hd.const_mul A) (integrable_const B),integral_const_mul,integral_const,
        probReal_univ,one_smul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left h₁ hA) _

theorem Error.one [μ.IsOpenPosMeasure] (d : Error μ K C) (he : 0 < ε)
    {B : ℝ} (hB : 0 < B) (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, Row μ (K h x) →
      ∀ p : X → ℝ, Continuous p → (∀ y, |p y| ≤ B) →
        (∀ y, dist x y < δ → |p y - p x| ≤ ε/2/C) →
        |step μ h p x - act μ (K h x) p| ≤ h*ε := by
  have hC := d.positive
  have hε := half_pos he
  filter_upwards [self_mem_nhdsWithin,d.total,d.far δ hd (ε/2/(2*B)) (by positivity)]
    with h hh ht hf x hx p hp hb hδ
  have h₀ : 0 < h := hh
  rw [abs_sub_comm]
  refine le_trans (action_diff hx (density_row h x) hp (A := ε/2/C) (B := ε/2*h)
    (c := p x) (by positivity) (ht x) ?_) ?_
  swap
  · rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']
    exact le_of_eq (by ring)
  intro y
  rcases lt_or_ge (dist x y) δ with hw | hw
  · rw [mul_comm _ |p y - p x|]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hδ y hw) (abs_nonneg _))
      (mul_nonneg hε.le h₀.le)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hu : |p y-p x| ≤ 2*B := by linarith [abs_sub (p y) (p x),hb x,hb y]
  apply le_trans (mul_le_mul (hf _ _ hw) hu (abs_nonneg _) (by positivity))
  rw [mul_right_comm,div_mul_cancel₀ _ (by positivity)]
end
end PolarHeat.Walk
