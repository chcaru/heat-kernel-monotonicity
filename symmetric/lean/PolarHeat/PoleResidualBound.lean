/-
Bound the differentiated heat response at an arbitrary observation point, uniformly for small positive times.
-/
import PolarHeat.PoleResponse
import PolarHeat.PatchComparisonData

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

include k b

variable {M : E → ℝ} (hn : 2 * ((1:ℕ):ℝ) < -halfDim E + n)
  (hm : ∀ a ∈ S, 0 < M a ∧ Trial E (trial G F r χ n a)
      (force G F r χ n a) ∧
      Initial μ K (trial G F r χ n a) (fun t y => K t y (F a 0) * M a))
include hn hm

theorem derivative_residual (ha : a ∈ S) (v : E) (ht : 0 < t) (y : X) :
    Residual E μ K t y (variation (force G F r χ n) a v)
      (variation (trial G F r χ n) a v t y -
        (M a * (fderiv ℝ (k.sectionAt t ∘ (chartAt E x).symm) a v) y +
          fderiv ℝ M a v * K t y (F a 0))) := by
  have he := b.derivative_response k hn hm ha v ht y
  rw [ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,k.section_apply ht,
    ← b.base a ha,k.balance t ht (F a 0) y,Vary.derivative_value b.domain
      (fun _ h z => b.trial_regular h z n 1 t) ha] at he
  exact he.agree (fun s hs z => b.slab_variation hn ha v s hs z)

open Real
set_option maxHeartbeats 500000 in
theorem derivative_bound (ha : a ∈ S) (v : E) (hl : 2 ≤ n) :
    ∃ R > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y,
      |variation (trial G F r χ n) a v t y -
        (M a * (fderiv ℝ (k.sectionAt t ∘ (chartAt E x).symm) a v) y +
          fderiv ℝ M a v * K t y (F a 0))| ≤
        t * trial G F r χ n a t y + t * exp (-R/(4*t)) := by
  have hi := hm a ha
  obtain ⟨_,_,hp⟩ := b.size (isCompact_singleton (x := a)) (Set.singleton_subset_iff.mpr ha) n
  obtain ⟨Q,hQ,hq⟩ := (defect_form (b.moving.normal a) b.cutoff n
    (ball (0:E) r)).dominates (b.moving.normal a) b.cutoff b.support (b := 0) (by omega) n
  have hg : Controlled (force G F r χ n a) (trial G F r χ n a) 0 := by
    refine ⟨Q,hQ,?_⟩
    filter_upwards [hq] with t ht y
    by_cases hy : y ∈ F a '' ball 0 r
    · obtain ⟨u,hu,rfl⟩ := hy
      rw [force,trial,(b.window a ha).value hu,(b.window a ha).value hu]
      exact ht u
    simp only [force,trial,Window.push,if_neg hy,abs_zero,mul_zero,zero_add]
    exact (exp_pos _).le
  obtain ⟨R,hR,he⟩ := Residual.control k hi.2.1 hi.2.2
    (hp.mono fun _ h x => (h a (Set.mem_singleton _) x).1) (b.pole_control ha v hl)
    hg (b.variation_continuous hn ha v)
  refine ⟨R,hR,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht hp y
  simpa using ht y _ (b.derivative_residual k hn hm ha v hp y)
end Moving.Patch
end
end PolarHeat.Riemann
