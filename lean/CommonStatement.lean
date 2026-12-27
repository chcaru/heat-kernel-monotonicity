/-
Statements for Sections 6–8 of short-rises. MetricStatement.lean spells
out the atlas, trace metric, length and heat equation. Here main
constructs a single segment up to translation for the entire half-line
of times. The integral kernels are measured against Haar probability.
The exact criterion for absolute convergence off the pole and the
rational sequence of witnesses appear in maximal and schedule_times.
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
  have hν : Admissible n ν := Admissible.of_moment hne hp hi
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

theorem curvature (hn : 0 < n) (ht : 0 < t) {X : Mat n} (hX : Tangent X) (a g : SU n) :
    |deriv (deriv (fun r => heat t a (g * ray X hX.path r))) 0| ≤
    8 * (-(X*X).trace).re * (heat (t/4) a a / t) * √(heat t a g) := by
  have hf := funext fun s => (CommonRay.first hn ht hX (a⁻¹*g) s).deriv
  have hv := (CommonRay.second hn ht hX (a⁻¹*g) 0).deriv
  rw [ray_start,mul_one] at hv
  simp only [heat,← mul_assoc,inv_mul_cancel,hf,hv]
  exact CommonRay.curvature hn ht hX _

theorem maximal (hn : 4 ≤ n) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t) :
    (∀ x : SU n, x ≠ 1 → Integrable (fun t => density t x - if 1 ≤ t then 1 else 0) ν) ↔
    (∀ b : ℝ, 0 < b → Integrable (fun t => if 1 ≤ t then
      exp (-t*(((n:ℝ)^2-1)/n)) else exp (-b/t)) ν) :=
  (CommonRay.maximal hn hne hp).trans ⟨fun h => h.moment,fun hi => ⟨hne,hp,hi⟩⟩

theorem off_pole (hn : 4 ≤ n) (h : Axes B) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t)
    (hi : ∀ x : SU n, x ≠ 1 → Integrable (fun t => density t x - if 1 ≤ t then 1 else 0) ν) :
    Increases h (fun g : SU n => ∫ t, density t g - if 1 ≤ t then 1 else 0 ∂ν) :=
  positive hn h ((CommonRay.maximal hn hne hp).mp hi)

/- In this group of statements n = ℓ + 2. The turns have one exceptional coordinate,
    followed by one top coordinate and ℓ bottom coordinates, with zero sum. -/
variable {ℓ : ℕ} {C : Fin d → Mat (ℓ+2)} {u v : ℕ → ℝ}

theorem schedule_geometry (hm : 2 ≤ ℓ) (h : Axes C) :
    ∀ᶠ k : ℕ in atTop,
      let y := 1/((ℓ+1:ℕ):ℝ) - 1/((k:ℝ)+1)
      let z := (1+y)/((ℓ:ℝ)+2)
      let U : Fin (ℓ+2) → ℝ := Fin.cons (y-z) (Fin.cons (1-z) (fun _ => -z))
      let R := √(cost (generator U))
      y ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < R ∧
      (∀ r, (onAxis ℓ y r).val = point (r • U)) ∧ ∀ a : SU (ℓ+2),
        let γ := fun r => a * onAxis ℓ y (r/R)
        γ 0 = a ∧ h.Segment γ R ∧
        (∀ r s, 0 ≤ r → r ≤ s → s ≤ R → h.space.dist (γ r) (γ s) = s-r) :=
  rational_segment hm h

theorem schedule_times (hm : 2 ≤ ℓ) (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      let u := 1/((k:ℝ)+1)
      let y := 1/((ℓ+1:ℕ):ℝ) - u
      let J := Set.Icc (1-u^2) 1
      y ∈ Set.Ioo (0:ℝ) 1 ∧ 1-u^2 ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ a : SU (ℓ+2), ∀ t, τ ≤ t →
        let f := fun s => heat t a (a * onAxis ℓ y s)
        (∀ r ∈ J, c*u*exp (-t*(((↑(ℓ+2:ℕ):ℝ)^2-1)/↑(ℓ+2:ℕ))) ≤ deriv f r) ∧
        StrictMonoOn f J :=
  CommonRay.schedule_times hm hτ

theorem schedule_mixture (hm : 2 ≤ ℓ) (hne : ν ≠ 0) (hp : ∀ᵐ t ∂ν, 0 < t)
    (hi : ∀ x : SU (ℓ+2), x ≠ 1 → Integrable (fun t => density t x - if 1 ≤ t then 1 else 0) ν) :
    Scheduled ℓ (fun x => ∫ t, density t x - if 1 ≤ t then 1 else 0 ∂ν) :=
  CommonRay.schedule_mixture hm hne hp hi

theorem schedule_finite (hm : 2 ≤ ℓ) [IsFiniteMeasure ν] (hne : ν ≠ 0)
    (hp : ∀ᵐ t ∂ν, 0 < t) : Scheduled ℓ (fun x => ∫ t, density t x ∂ν) :=
  CommonRay.schedule_finite hm hne hp

theorem schedule_fractional (hm : 2 ≤ ℓ) (hb : 0 < β) :
    Scheduled ℓ (fun x => (∫ t in Set.Ioi (0:ℝ), t ^ (β-1) * (density t x - 1)) / Gamma β) :=
  CommonRay.schedule_fractional hm hb

theorem schedule (hm : 2 ≤ ℓ) (hτ : 0 < τ)
    (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k) (ht : Tendsto u atTop (𝓝 0))
    (hs : Tendsto (fun k => v k/u k) atTop (𝓝 0)) :
    Works ℓ (fun t : Set.Ici τ => density t.val) (fun t => fast (ℓ+2) t.val) u v ∧
    ∀ ν : Measure ℝ, ν ≠ 0 → (∀ᵐ t ∂ν, 0 < t) → OffPoleIntegral (ℓ+2) ν →
      Works ℓ (fun _ : Unit => mixture ν) (fun _ => 1) u v :=
  ⟨(time_terminal hm hτ).works (fun _ => exp_pos _) hu hv ht hs,fun _ hne hp hi =>
    (mix_terminal hm ((CommonRay.maximal (by omega) hne hp).mp hi)).works
      (fun _ => zero_lt_one) hu hv ht hs⟩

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
#print axioms curvature
#print axioms maximal
#print axioms off_pole
#print axioms schedule_geometry
#print axioms schedule_times
#print axioms schedule_mixture
#print axioms schedule_finite
#print axioms schedule_fractional
#print axioms schedule

end
end CommonStatement
