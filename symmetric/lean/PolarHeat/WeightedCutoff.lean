/-
Uniform heat-weighted error bounds on the support and its transition region.
-/
import PolarHeat.CutoffPenalty
import PolarHeat.ErrorEnvelope
import PolarHeat.InteriorError
import PolarHeat.ManifoldGaussian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

namespace Window

variable (w : Window E φ g U)

include w
variable {j b l : ℕ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) (c : Truncation χ) (hs : tsupport χ ⊆ U)
include k c hs

open Real Reflections
variable [BorelSpace X] (M : Symmetric E X) {ρ : ℝ}
include M

omit [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem weighted (ha : a ∈ U) (hd : GapAt φ χ a ρ) (hp : 0 < ρ)
    (hf : ErrorForm U χ n j f) (hi : InteriorError U χ n j f)
    (hn : j + b < n) (l : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Ioo 0 t, ∀ x ∈ ball (φ a) ρ, ∀ y,
      K (t-s) x y * (2 * |push φ U f s y|) ≤
        K (t-s) x y * (s^b * push φ U (cutoff g χ l) s y) +
          exp (-((‖a‖+2*ρ)^2)/(4*t)) := by
  obtain ⟨_,_,hC⟩ := c.size w.normalized l
  have hh := (hi.dominates w.normalized c hs hn l).and
    ((hf.envelope c hs (sq_pos_of_pos hp)).and
      (hC.and ((M.gaussian k).2 _ (sq_pos_of_pos hp))))
  obtain ⟨δ,hδ,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht s hst x hx y
  have ht' := sub_pos.mpr hst.2
  obtain ⟨hm,he,hc,_⟩ := hv (show s ∈ Set.Ioo 0 δ from ⟨hst.1,hst.2.trans ht.2⟩)
  have hu := (hv (show t-s ∈ Set.Ioo 0 δ from ⟨ht',by linarith [ht.2,hst.1]⟩)).2.2.2
  by_cases hy : y ∈ φ '' U
  · obtain ⟨z,hz,rfl⟩ := hy
    rw [w.value hz,w.value hz]
    have hk := k.nonneg ht' x (φ z)
    have h₀ := mul_nonneg hk (mul_nonneg (pow_nonneg hst.1.le b) (hc z).1)
    by_cases hz' : z ∈ tsupport χ
    · by_cases hv' : χ =ᶠ[𝓝 z] fun _ => 1
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hm _ hz' hv') hk) (exp_pos _).le
      refine le_add_of_nonneg_of_le h₀ ?_
      exact (mul_le_mul ((le_abs_self _).trans (hu _ _)) (he _ hz')
        (by positivity) (exp_pos _).le).trans (w.penalty ha hd hp hx hz hz' hv' hst.1 hst.2)
    rw [hf.1 s z hz',abs_zero,mul_zero,mul_zero]
    exact add_nonneg h₀ (exp_pos _).le
  simp only [push,if_neg hy,abs_zero,mul_zero,zero_add]
  exact (exp_pos _).le
end Window
end
end PolarHeat.Riemann
