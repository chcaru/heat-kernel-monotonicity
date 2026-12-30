/-
The polynomial bound is uniform in the evaluation point and on every compact subset of the pole coordinates.
-/
import PolarHeat.UnitSlabEstimate

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

namespace Moving.Patch

variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}
    (b : Moving.Patch x G F Z r d χ S)

open Response
variable {M : E → ℝ} (hn : 2 * (m:ℝ) < -halfDim E + n)
    (hm : ∀ a ∈ S,0 < M a ∧ Trial E (trial G F r χ n a)
      (force G F r χ n a) ∧
      Initial μ K (trial G F r χ n a) (fun t y => K t y (F a 0) * M a))

include k b hn hm
theorem section_bound (ht : t ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ S) :
    t^n * ‖iteratedFDeriv ℝ m (k.sectionAt t ∘ (chartAt E x).symm) a‖ ≤
      2 * ‖iteratedFDeriv ℝ m (input G F r χ n M) a‖ := by
  have hs := ((b.smooth_section k ht.1).contDiffAt (b.domain.mem_nhds ha)).of_le
    (show (m:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have he := b.slab_estimate k hn hm ht ha
  change ‖iteratedFDeriv ℝ m ((t^n) • (k.sectionAt t ∘ (chartAt E x).symm)) a‖ ≤ _ at he
  rwa [iteratedFDeriv_const_smul_apply hs,norm_smul,Real.norm_of_nonneg (pow_nonneg ht.1.le n)] at he

theorem local_bound {P : Set E} (hP : IsCompact P) (hS : P ⊆ S) :
    ∃ C : ℝ,0 < C ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ p ∈ P,
      t^n * ‖iteratedFDeriv ℝ m (k.sectionAt t ∘ (chartAt E x).symm) p‖ ≤ C := by
  have he : ContinuousOn (iteratedFDeriv ℝ m (input G F r χ n M)) P :=
    fun p hp => (((b.smooth_input k hn hm).contDiffAt (b.domain.mem_nhds (hS hp))).continuousAt_iteratedFDeriv
      le_rfl).continuousWithinAt
  obtain ⟨C,hC⟩ := hP.exists_bound_of_continuousOn he
  exact ⟨2*|C|+1,by positivity,fun _ ht _ hp => (b.section_bound k hn hm ht (hS hp)).trans
    (by linarith [(hC _ hp).trans (le_abs_self C)])⟩

end Moving.Patch
end
end PolarHeat.Riemann
