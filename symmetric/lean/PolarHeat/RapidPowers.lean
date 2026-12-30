/-
Polynomial eigenvalue counting turns bounds for every shifted Laplacian power into rapid summability.
-/
import PolarHeat.IntrinsicRegularity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

variable {U : Rate E X → C(X,ℝ)} {u : X → ℝ} {x : X}

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [BorelSpace X] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
theorem size_le (i : Rate E X) : D.size i ≤ D.weight i := by
  have hs : 0 ≤ D.size i := by unfold size; positivity
  have hx := nonneg i
  unfold weight
  nlinarith

set_option maxHeartbeats 400000 in
theorem rapid_of_powers (hf : ∀ k : ℕ, ∃ g : C(X,ℝ), ∀ i : Rate E X,
    D.part i g = (i.1 + 1)^k • D.part i f) : D.Rapid (fun i => D.part i f) := by
  refine ⟨fun i => D.system i _,fun m => ?_⟩
  let d := finrank ℝ E
  let k := (d+1)*(m+1)+d*2
  obtain ⟨g,hg⟩ := hf k
  obtain ⟨C,hC,hc⟩ := D.count.growth
  obtain ⟨B,hB,hb⟩ := D.polynomial
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective
    (D.count.increasing D.law).injective
  have hw (i) := zero_le_one.trans (D.weight_ge i)
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hw i) _) (norm_nonneg _))
    ?_ (hs.mul_left (B^(m+1) * C ^ 2 * ‖g‖))
  intro i
  have hx := nonneg i
  have hidx : 0 < (idx E X i:ℝ) := by exact_mod_cast D.count.positive i
  have he : (i.1+1)^k * ‖D.part i f‖ ≤ D.weight i * ‖g‖ := by
    rw [← Real.norm_of_nonneg (by positivity : 0 ≤ (i.1+1)^k),← norm_smul,← hg]
    exact (D.part_bound i g).trans (mul_le_mul_of_nonneg_right (D.size_le i) (norm_nonneg _))
  simp only [Function.comp_apply,mul_one_div,le_div_iff₀ (sq_pos_of_pos hidx)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (i.1+1)^k)
  have hg' := mul_le_mul (pow_le_pow_left₀ (hw i) (hb i) (m+1))
    (pow_le_pow_left₀ hidx.le (hc _ hx) 2) (sq_nonneg _) (by positivity)
  calc
    _ = D.weight i ^ m * ((i.1+1)^k * ‖D.part i f‖) * (idx E X i:ℝ)^2 := by ring
    _ ≤ D.weight i ^ m * (D.weight i * ‖g‖) * (idx E X i:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (pow_nonneg (hw i) _)) (sq_nonneg _)
    _ = (D.weight i ^ (m+1) * (idx E X i:ℝ)^2) * ‖g‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hg' (norm_nonneg g)).trans_eq (by
      unfold k d
      rw [mul_pow B,mul_pow C,pow_add (i.1+1) ((finrank ℝ E+1)*(m+1)),pow_mul,pow_mul]
      ac_rfl)

end Decomposition

end
end PolarHeat.Riemann.Modes
