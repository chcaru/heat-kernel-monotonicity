/-
Evaluation systems at the distinct rates and convergence of every damped spectral moment.
-/
import PolarHeat.DampedPowers

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] {μ : Measure X}

variable (E μ) in
structure Decomposition where
  count : Counting E X
  law : Law μ
  H : Rate E X → Type
  [normed : ∀ i, NormedAddCommGroup (H i)]
  [inner : ∀ i, InnerProductSpace ℝ (H i)]
  [fdim : ∀ i, FiniteDimensional ℝ (H i)]
  j : ∀ i, H i →ₗ[ℝ] C(X,ℝ)
  p : ∀ i, System μ (space E X i.1) (j i)

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [BorelSpace X]

theorem decompose (s : Symmetric E X) (v : ProbabilityVolume E μ) :
    Nonempty (Decomposition E μ) := by
  haveI := v.1
  haveI := s.openPos v
  let c := counting s v
  choose H m b d j p using fun i => system_exists μ (c.level i).finite
  exact ⟨⟨c,s.law v,H,j,p⟩⟩

namespace Decomposition
variable (D : Decomposition E μ)

open Module
def size (i : Rate E X) : ℝ := finrank ℝ (D.H i)
def kernel (i : Rate E X) (x : X) : C(X,ℝ) := D.j i (value (D.j i) x)

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [BorelSpace X] in
theorem bound (i : Rate E X) : D.size i ≤ (idx E X i : ℝ) := by
  haveI := D.count.dim (nonneg i)
  have h := Submodule.finrank_mono (part (E := E) (X := X) (a := i.1) le_rfl)
  rw [← (D.p i).image,LinearMap.finrank_range_of_inj (D.p i).injective] at h
  exact Nat.cast_le.mpr h

variable [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

include D in
theorem summable {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Summable fun i : Rate E X => (i.1+1)^k * Real.exp (-i.1*t) := by
  obtain ⟨C,_,hc⟩ := D.count.growth
  exact moments (D.count.increasing D.law).injective D.count.positive nonneg
    (fun i => hc _ (nonneg i)) ht k

theorem trace {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Summable fun i => D.size i * (i.1+1)^k * Real.exp (-i.1*t) := by
  obtain ⟨C,_,hc⟩ := D.count.growth
  refine Summable.of_nonneg_of_le (fun i => by
    have := nonneg i
    unfold size
    positivity) ?_ ((D.summable ht (finrank ℝ E + k)).mul_left C)
  intro i
  have hx := nonneg i
  rw [pow_add,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((D.bound i).trans (hc _ hx)) (by positivity)) (by positivity)
end Decomposition

end
end PolarHeat.Riemann.Modes
