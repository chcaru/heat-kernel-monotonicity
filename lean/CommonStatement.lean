/-
Statements for Section 6 of short-rises. MetricStatement.lean spells
out the atlas, trace metric, length and heat equation. Here main
constructs a single segment up to translation for the entire half-line
of times. The integral kernels are measured against Haar probability.
Their pointwise integral formulas are required to converge off the pole.
-/
import CommonRay

open HeatKernel.FirstFoot HeatKernel.FirstFoot.Turns HeatKernel.FirstFoot.Geometric
open HeatKernel.FirstFoot.MatrixHeat HeatKernel.FirstFoot.MetricHeat
open HeatKernel.FirstFoot.CommonRay HeatKernel.FirstFoot.Weyl
open MeasureTheory Filter Real Bundle Manifold
open scoped Topology Matrix.Norms.L2Operator ContDiff Manifold InnerProductSpace

namespace CommonStatement
noncomputable section

variable {n d : ℕ} {B : Fin d → Mat n} {t τ β : ℝ} {ν : Measure ℝ}

theorem main (hn : 4 ≤ n) (hτ : 0 < τ) :
    ∃ (B : Fin (n^2-1) → Mat n) (h : Axes B),
    let hp : 0 < n := by omega
    (∀ a, Kernel hp h a (fun s => heat s a) ∧
      ∀ K, Kernel hp h a K → ∀ s, 0 < s → K s = heat s a) ∧
    ∃ (X : Mat n) (hX : PathInGroup X),
      let R := √((-(X*X).trace).re)
      star X = -X ∧ X.trace = 0 ∧ 0 < R ∧
      ∃ b ∈ Set.Ioo (0:ℝ) R, ∃ c : ℝ, 0 < c ∧ ∀ a : SU n,
        letI := h.atlasData
        letI := h.bundle
        letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
        let γ := fun r => a * ray X hX (r/R)
        γ 0 = a ∧ ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Params (n^2-1)) ∞ γ ∧
        (∀ r, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Params (n^2-1)) γ r 1‖ₑ = 1) ∧
        Isometry (fun r : Set.Icc (0:ℝ) R => γ r.val) ∧
        (∀ r s, 0 ≤ r → r ≤ s → s ≤ R → h.space.dist (γ r) (γ s) = s-r) ∧
        ∀ t, τ ≤ t →
          let k := fun r => heat t a (γ r)
          (∀ r ∈ Set.Icc b R, c * exp (-(t-τ)*(((n:ℝ)^2-1)/n)) < deriv k r) ∧
          StrictMonoOn k (Set.Icc b R) := by
  have hp : 0 < n := by omega
  obtain ⟨B,h⟩ := coordinates_exist hp
  obtain ⟨X,hX,hT,_,_,hc,b,hb,c,hc',hr⟩ := common hn hτ h
  refine ⟨B,h,fun a => ⟨intrinsic_heat hp h a,fun _ hk _ hs => hk.unique hs⟩,
    X,hX,hT.1,hT.2,sqrt_pos_of_pos hc,b,hb,c,hc',fun a => ?_⟩
  obtain ⟨h0,⟨hs,hi⟩,hd,hk⟩ := hr a
  exact ⟨h0,hs,h.speedArc a hX hT hc,hi,hd,hk⟩

theorem short_time (hn : 0 < n) (h : Axes B) (a x : SU n) :
    Tendsto (fun t => -4*t * log (heat t a x)) (𝓝[>] 0) (𝓝 ((h.space.dist a x)^2)) :=
  varadhan hn h a x

theorem criterion (hn : 4 ≤ n) (h : Axes B) (a : SU n) {E : Set ℝ}
    (he : E.Nonempty) (hp : E ⊆ Set.Ioi 0) :
    (∃ (γ : ℝ → SU n) (R : ℝ), γ 0 = a ∧ h.Segment γ R ∧
      ∃ b ∈ Set.Ioo (0:ℝ) R, ∀ t ∈ E, StrictMonoOn (fun s => heat t a (γ s)) (Set.Icc b R)) ↔
      0 < sInf E :=
  CommonRay.criterion hn h a he hp

theorem comparison (hn : 4 ≤ n) (h : Axes B) (a : SU n) {E : Set ℝ}
    (he : E.Nonempty) (hp : E ⊆ Set.Ioi 0) :
    (∃ x y, h.space.dist a x < h.space.dist a y ∧ ∀ t ∈ E, heat t a x ≤ heat t a y) ↔
      0 < sInf E :=
  pair_criterion hn h a he hp

theorem countable (hn : 4 ≤ n) (h : Axes B) (a : SU n) :
    ∃ (γ : ℕ → ℝ → SU n) (R b : ℕ → ℝ),
      (∀ i, γ i 0 = a ∧ h.Segment (γ i) (R i) ∧ b i ∈ Set.Ioo (0:ℝ) (R i)) ∧
      ∀ t, 0 < t → ∃ i, ∀ s, t ≤ s →
        StrictMonoOn (fun r => heat s a (γ i r)) (Set.Icc (b i) (R i)) :=
  CommonRay.countable hn h a

theorem finite_pairs (hn : 0 < n) (h : Axes B) (a : SU n) {ι : Type} [Fintype ι]
    (x y : ι → SU n) (hd : ∀ i, h.space.dist a (x i) < h.space.dist a (y i)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, heat t a (y i) < heat t a (x i) :=
  CommonRay.finite_pairs hn h a x y hd

theorem gradient (hn : 0 < n) (ht : 0 < t) {X : Mat n} (hX : Tangent X) (a g : SU n) :
    (deriv (fun r => heat t a (g * ray X hX.path r)) 0)^2 ≤
      4 * (-(X*X).trace).re * (heat (t/2) a a / t) * heat t a g := by
  have hv := (CommonRay.first hn ht hX (a⁻¹*g) 0).deriv
  rw [ray_start,mul_one] at hv
  simp only [heat,← mul_assoc,inv_mul_cancel,hv]
  exact CommonRay.gradient hn ht hX _

/-- This expands the conclusion used for both integrals and mixtures. -/
theorem increasing (h : Axes B) {f : SU n → ℝ} (hf : Increases h f) :
    ∃ (X : Mat n) (hX : PathInGroup X),
      let R := √((-(X*X).trace).re)
      star X = -X ∧ X.trace = 0 ∧ 0 < R ∧
      ∃ b ∈ Set.Ioo (0:ℝ) R, ∀ a : SU n,
        letI := h.atlasData
        letI := h.bundle
        letI := h.space.toPseudoMetricSpace.toPseudoEMetricSpace
        let γ := fun r => a * ray X hX (r/R)
        let F := fun r => f (a⁻¹ * γ r)
        γ 0 = a ∧ ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) ∞ γ ∧
        (∀ r, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) γ r 1‖ₑ = 1) ∧
        Isometry (fun r : Set.Icc (0:ℝ) R => γ r.val) ∧
        (∀ r ∈ Set.Icc b R, 0 < deriv F r) ∧ StrictMonoOn F (Set.Icc b R) := by
  obtain ⟨X,hX,hT,_,_,hc,b,hb,hr⟩ := hf
  refine ⟨X,hX,hT.1,hT.2,sqrt_pos_of_pos hc,b,hb,fun a => ?_⟩
  obtain ⟨h0,⟨hs,hi⟩,_,hd,hm⟩ := hr a
  exact ⟨h0,hs,h.speedArc a hX hT hc,hi,hd,hm⟩

theorem mixtures (hn : 4 ≤ n) (h : Axes B) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t)
    (hi : ∃ k : ℕ, Integrable (fun t => if 1 ≤ t then
      exp (-t*(((n:ℝ)^2-1)/n)) else t^k) ν) :
    (∀ g : SU n, g ≠ 1 → Integrable (fun t => density t g - if 1 ≤ t then 1 else 0) ν) ∧
    Increases h (fun g : SU n => ∫ t, density t g - if 1 ≤ t then 1 else 0 ∂ν) := by
  have hν : Admissible n ν := ⟨hne,hp,hi⟩
  exact ⟨fun _ hg => mixture_integrable (by omega) hν hg,positive hn h hν⟩

theorem finite (hn : 4 ≤ n) (h : Axes B) [IsFiniteMeasure ν] (hne : ν ≠ 0)
    (hp : ∀ᵐ t ∂ν, 0 < t) :
    (∀ g : SU n, g ≠ 1 → Integrable (fun t => density t g) ν) ∧
    Increases h (fun g : SU n => ∫ t, density t g ∂ν) :=
  finite_mixture hn h hne hp

theorem fractional (hn : 4 ≤ n) (h : Axes B) (hb : 0 < β) :
    (∀ g : SU n, g ≠ 1 →
      IntegrableOn (fun t => t ^ (β-1) * (density t g - 1)) (Set.Ioi (0:ℝ))) ∧
    Increases h (fun g : SU n =>
      (∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * (density t g - 1)) / Gamma β) :=
  ⟨fun _ hg => potential_int (by omega) hb hg,CommonRay.fractional hn h hb⟩

theorem mean_zero (hn : 2 ≤ n) (a : SU n) (hb : 0 < β) :
    let hp : 0 < n := by omega
    Integrable (fun x => potential β (a⁻¹*x)) (haar hp) ∧
    (∫ x, potential β (a⁻¹*x) ∂haar hp) = 0 :=
  potential_mean hn a hb

theorem green (hn : 2 ≤ n) (h : Axes B) (a : SU n) (f : SU n → ℝ) :
    letI := h.atlasData
    let hp : 0 < n := by omega
    ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,ℝ) 2 f →
    (∫ x, potential 1 (a⁻¹*x) * h.beltrami f x ∂haar hp) = (∫ x, f x ∂haar hp) - f a :=
  fun hf => CommonRay.green hn h a ((h.regular_atlas f).mpr hf)

theorem multiplier (hn : 2 ≤ n) (h : Axes B) (a : SU n) (f : SU n → ℝ)
    {μ : ℝ} (hp : 0 < μ) (he : ∀ x, h.beltrami f x = -μ * f x) (hb : 0 < β) :
    letI := h.atlasData
    let hu : 0 < n := by omega
    ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,ℝ) 2 f →
    (∫ x, potential β (a⁻¹*x) * f x ∂haar hu) = μ ^ (-β) * f a :=
  fun hf => CommonRay.multiplier hn h a ((h.regular_atlas f).mpr hf) hp he hb

#print axioms main
#print axioms short_time
#print axioms criterion
#print axioms comparison
#print axioms countable
#print axioms finite_pairs
#print axioms gradient
#print axioms increasing
#print axioms mixtures
#print axioms finite
#print axioms fractional
#print axioms mean_zero
#print axioms green
#print axioms multiplier

end
end CommonStatement
