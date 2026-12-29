/-
A bounded Hessian of the logarithmic correction suffices for the
distance-Gaussian approximation. No curvature coefficient is needed.
-/
import PolarHeat.GaussianControl

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


/-- Estimates at the diagonal and away from it. The normalization is
set by the Markov property. -/
structure Estimates (K : ℝ → X → X → ℝ) (a : X) (D B r : ℝ) : Prop where
  ratio : 0 < D
  bound : 0 < B
  radius : 0 < r
  double : ∀ᶠ h in 𝓝[>] (0:ℝ), K h a a ≤ D * K (2*h) a a
  correction : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, dist x y ≤ r →
    |log (K h x y) - log (K h a a) + dist x y ^ 2 / (4*h)| ≤ B * dist x y ^ 2
  upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y,
    |K h x y| ≤ exp ((ε - dist x y ^ 2)/(4*h))

lemma exp_linear {x b : ℝ} (h : |x| ≤ b) : |exp x-1| ≤ b*exp b := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hb : 0 ≤ b := (abs_nonneg _).trans h
  rw [abs_le]
  constructor
  · linarith [Real.add_one_le_exp x,mul_le_mul_of_nonneg_left (Real.add_one_le_exp b) hb,
      sq_nonneg b]
  have he : 1-b ≤ exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hv := mul_le_mul_of_nonneg_right he (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hv
  linarith [mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) hb]

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma bump_broaden (hh : 0 < h) (x y : X) :
    dist x y ^ 2 * bump h x y ≤ (8*h) * bump (2*h) x y := by
  let u := dist x y ^ 2 / (8*h)
  have he : bump (2*h) x y = exp u * bump h x y := by
    rw [bump,bump,← exp_add]
    congr 1
    unfold u
    field_simp
    ring
  rw [he,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (positive ..).le
  exact (mul_div_cancel₀ (dist x y ^ 2) (by positivity : (8:ℝ)*h ≠ 0)).symm.le.trans
    (mul_le_mul_of_nonneg_left (show u ≤ exp u by linarith [add_one_le_exp u]) (by positivity))

variable {B D r : ℝ}

def remainder (K : ℝ → X → X → ℝ) (a : X) (h : ℝ) (x y : X) :=
  log (K h x y) - log (K h a a) + dist x y ^ 2 / (4*h)

def amp (K : ℝ → X → X → ℝ) (a : X) (h : ℝ) := K h a a

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma Kernel.exact (p : Kernel μ K) (hh : 0 < h) (a x y : X) :
    K h x y = exp (remainder K a h x y) * (amp K a h * bump h x y) := by
  rw [amp,bump,remainder,exp_add,exp_sub,exp_log (p.pos _ hh _ _),exp_log (p.pos _ hh _ _),
    neg_div,exp_neg]
  have := p.pos h hh a a
  field_simp

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma Estimates.near (e : Estimates K a D B r) (p : Kernel μ K) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y, dist x y ≤ r →
      |K h x y - amp K a h * bump h x y| ≤
        (8*B*D*exp (B*r^2)^2)*h*K (2*h) x y := by
  have hB := e.bound
  have hD := e.ratio
  filter_upwards [self_mem_nhdsWithin,e.double,e.correction,twice_time.eventually e.correction]
    with h hh hd hc hf x y hxy
  change 0 < h at hh
  let E := exp (B*r^2)
  have hE : 0 < E := exp_pos _
  have hK : 0 < amp K a h := p.pos _ hh _ _
  have hK' : 0 < amp K a (2*h) := p.pos _ (by positivity) _ _
  have h0 := positive h x y
  have h₂ := positive (2*h) x y
  have hq := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg e.radius.le).mpr hxy) hB.le
  have hn : exp (-remainder K a (2*h) x y) ≤ E :=
    exp_le_exp.mpr ((neg_le_abs _).trans ((hf x y hxy).trans hq))
  have hu : amp K a (2*h) * bump (2*h) x y ≤ E * K (2*h) x y := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (p.pos _ (by positivity) x y).le)
    rw [p.exact (by positivity : 0 < 2*h) a x y,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  have hl := (exp_linear (hc x y hxy)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hq) (by positivity))
  change |exp (remainder K a h x y) - 1| ≤ B * dist x y ^ 2 * E at hl
  rw [p.exact hh a x y,← sub_one_mul,abs_mul,abs_of_pos (mul_pos hK h0)]
  calc
    _ ≤ B * dist x y ^ 2 * E * (amp K a h * bump h x y) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = B * E * amp K a h * (dist x y ^ 2 * bump h x y) := by ring
    _ ≤ B * E * (D * amp K a (2*h)) * (8*h * bump (2*h) x y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
        (bump_broaden hh _ _) (by positivity) (by positivity)
    _ = (8*B*D*E*h) * (amp K a (2*h) * bump (2*h) x y) := by ring
    _ ≤ (8*B*D*E*h) * (E * K (2*h) x y) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by unfold E;ring
end
end PolarHeat.Walk
