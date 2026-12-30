/-
Realize the trial minus the mass-weighted kernel as the response of the moving forcing.
-/
import PolarHeat.HeatResponse
import PolarHeat.HeatBalance
import PolarHeat.KernelSections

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

theorem mass (hn : halfDim E < n) :
    ∃ M : E → ℝ, ∀ a ∈ S, 0 < M a ∧ Trial E (trial G F r χ (n+1) a)
      (force G F r χ (n+1) a) ∧
       Initial μ K (trial G F r χ (n+1) a) (fun t y => K t y (F a 0) * M a) := by
  have hh (a : E) (ha : a ∈ S) : ∃ m > (0:ℝ),
      Trial E (trial G F r χ (n+1) a) (force G F r χ (n+1) a) ∧
      Initial μ K (trial G F r χ (n+1) a) (fun t y => K t y (F a 0) * m) := by
    obtain ⟨R,C,h⟩ := (b.window a ha).trial b.cutoff b.support hn
    obtain ⟨m,hm,hi⟩ := h.initial k k.balance
    exact ⟨m,hm,h.toTrial,hi⟩
  choose! M hm hu hi using hh
  exact ⟨M,fun a ha => ⟨hm a ha,hu a ha,hi a ha⟩⟩

theorem relation (hn : 2 * (m:ℝ) < -halfDim E + n) (ht : 0 < t) (ha : a ∈ S)
    {c : ℝ} (hu : Trial E (trial G F r χ n a) (force G F r χ n a))
    (hi : Initial μ K (trial G F r χ n a) (fun s y => K s y (F a 0) * c)) :
    Response.Rel E t μ K (Vary.pack (slab G F r χ n t) a)
      (Vary.pack (fun p => trial G F r χ n p t) a - c • k.sectionAt t ((chartAt E x).symm a)) := by
  intro y
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,Vary.pack_eq
    (fun z => b.trial_regular ha z n m t),smul_eq_mul,k.section_apply ht,← b.base a ha,
    k.balance t ht (F a 0) y,mul_comm c]
  apply (Residual.exact_eval hu hi t y).agree
  intro s hs z
  rw [Response.inside _ hs,Vary.pack_eq (fun v => b.slab_regular hn ha v)]
  exact (if_pos hs.1).symm
end Moving.Patch
end
end PolarHeat.Riemann
