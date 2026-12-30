/-
Uniform short-time Gaussian estimates over each compact subpatch, with the sharp distance coefficient.
-/
import PolarHeat.PatchComparisonData
import PolarHeat.CommonGaussianRange
import PolarHeat.MassRegularity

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

variable {P : Set E} (hP : IsCompact P) (hS : P ⊆ S)
open Real
include k b hP hS

theorem compact_patch : ∃ c > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ P,
    Sharp K (halfDim E) c t (F p 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (halfDim E)
  obtain ⟨M,hM⟩ := b.mass k hn
  have hc := (normalize k (M := M) one_pos (b.weighted k (n := n+1) (m := 0)
    (by push_cast;linarith) hM one_pos)).continuousOn.mono hS
  obtain ⟨A,hA,ha⟩ := hP.exists_forall_le' hc (fun a ha => (hM a (hS ha)).1)
  obtain ⟨B,hb⟩ := hP.exists_bound_of_continuousOn hc
  obtain ⟨C,hC,hc'⟩ := b.size hP hS (n+1)
  obtain ⟨ρ,hρ,hl⟩ := b.lower hP hS (n+1)
  obtain ⟨R,hR,he⟩ := b.dominates hP hS n
  have hB : 0 < |B|+1 := by positivity
  refine ⟨_,positive_range hA hB hC hR hρ,?_⟩
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hc'.and he)
  filter_upwards [hc',hl,Ioo_mem_nhdsGT (lt_min hδ (show (0:ℝ) < 1/8 by norm_num))]
    with t h₁ h₂ ht p hp
  obtain ⟨htδ,ht'⟩ := lt_min_iff.mp ht.2
  have hu (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :=
    hd (show s ∈ Set.Ioo (0:ℝ) δ from ⟨hs.1,hs.2.trans htδ⟩)
  have hm : M p ≤ |B|+1 := (le_abs_self _).trans ((hb p hp).trans
    ((le_abs_self B).trans (le_add_of_nonneg_right one_pos.le)))
  have hg := hM p (hS hp)
  refine sharp_of_bounds (n := n) (f := trial G F r χ (n+1) p t) ht.1 ht'.le
    (by unfold halfDim;positivity) hC hA hB hR hρ (ha p hp) hm (fun y => k.nonneg ht.1 _ _)
    (fun y => ⟨(h₁ p hp y).1,?_⟩) (h₂ p hp) ?_
  · unfold comparisonWeight
    rw [← mul_assoc];exact (h₁ p hp y).2
  exact hg.2.1.compare_at k hg.2.2 hR ht.1 (by linarith)
    (fun s hs y => ((hu s hs).1 p hp y).1) (fun s hs => (hu s hs).2 p hp)
end Moving.Patch
end
end PolarHeat.Riemann
