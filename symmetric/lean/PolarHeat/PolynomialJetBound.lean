/-
Every compact Riemannian heat kernel has chart derivatives of all orders with uniform polynomial growth.
-/
import PolarHeat.UniformSectionJets
import PolarHeat.CompactGaussian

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

theorem row_smooth (ht : 0 < t) (y : X) :
    ContDiffOn ℝ ∞ (fun u => K t y ((chartAt E x).symm u)) S := by
  have he := (ContinuousMap.evalCLM (M := ℝ) ℝ y).contDiff.comp_contDiffOn
    (b.smooth_section k ht)
  refine he.congr ?_
  intro p _
  simp only [Function.comp_apply,ContinuousMap.evalCLM_apply,k.section_apply ht,k.balance t ht y]

theorem row_bound (ht : 0 < t) (y : X) (m : ℕ) (ha : a ∈ S) :
    ‖iteratedFDeriv ℝ m (fun u => K t y ((chartAt E x).symm u)) a‖ ≤
      ‖iteratedFDeriv ℝ m (k.sectionAt t ∘ (chartAt E x).symm) a‖ := by
  have h := BoundedGraph.function (ContinuousMap.evalCLM (M := ℝ) ℝ y)
    (fun u => u.norm_coe_le_norm y)
  rw [← one_mul ‖iteratedFDeriv ℝ m (k.sectionAt t ∘ (chartAt E x).symm) a‖]
  refine h.jets b.domain (fun p _ => ?_) ((b.smooth_section k ht).of_le
    (WithTop.coe_le_coe.mpr le_top)) ha
  simp only [Function.comp_apply,ContinuousMap.evalCLM_apply,k.section_apply ht,k.balance t ht y]

theorem polynomial (m : ℕ) {P : Set E} (hP : IsCompact P) (hS : P ⊆ S) :
    ∃ n : ℕ, ∃ C : ℝ,0 < C ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ y : X, ∀ p ∈ P,
      t^n * ‖iteratedFDeriv ℝ m (fun u => K t y ((chartAt E x).symm u)) p‖ ≤ C := by
  obtain ⟨n,hn⟩ := exists_nat_gt (halfDim E + 2*(m:ℝ))
  obtain ⟨M,hM⟩ := b.mass k (n := n) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  obtain ⟨C,hC,h⟩ := b.local_bound k (m := m) (n := n+1) (by push_cast;linarith) hM hP hS
  exact ⟨n+1,C,hC,fun _ ht y p hp => (mul_le_mul_of_nonneg_left
    (b.row_bound k ht.1 y m (hS hp)) (pow_nonneg ht.1.le _)).trans (h _ ht p hp)⟩

end Moving.Patch
end
end PolarHeat.Riemann
