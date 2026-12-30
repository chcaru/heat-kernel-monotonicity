/-
Estimate the ordinary kernel residual on the same scale used for the first variation.
-/
import PolarHeat.PoleResidualBound
import PolarHeat.TrialComparisonAt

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

open Real
omit hn [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [BorelSpace X] in
theorem value_bound (ha : a ∈ S) (hl : 2 ≤ n) :
    ∃ R > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y,
      0 ≤ trial G F r χ n a t y ∧
      |trial G F r χ n a t y - K t y (F a 0) * M a| ≤
        t * trial G F r χ n a t y + t * exp (-R/(4*t)) := by
  have hi := hm a ha
  obtain ⟨_,_,hp⟩ := b.size (isCompact_singleton (x := a)) (Set.singleton_subset_iff.mpr ha) n
  obtain ⟨R,hR,he⟩ := b.dominates (isCompact_singleton (x := a)) (Set.singleton_subset_iff.mpr ha)
    (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hp.and he)
  refine ⟨R,hR,?_⟩
  filter_upwards [hp,Ioo_mem_nhdsGT (lt_min hδ one_pos)] with t ht ht' y
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'.2
  have hv (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :=
    hd (show s ∈ Set.Ioo (0:ℝ) δ from ⟨hs.1,hs.2.trans h₁⟩)
  have hy := (ht a (Set.mem_singleton _) y).1
  refine ⟨hy,?_⟩
  have hh := hi.2.1.compare_at (n := n-1) k hi.2.2 hR ht'.1 h₂.le
    (fun s hs z => ((hv s hs).1 a (Set.mem_singleton _) z).1)
    (fun s hs => (hv s hs).2 a (Set.mem_singleton _)) y
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hy) le_rfl)
  rw [pow_succ]
  exact mul_le_of_le_one_left ht'.1.le (pow_le_one₀ ht'.1.le h₂.le)
end Moving.Patch
end
end PolarHeat.Riemann
