/-
A metric quotient test with exact summation of all lifts, including singular minimizers.
-/
import PolarHeat.CoverInputs
import PolarHeat.Obstruction
import PolarHeat.SecondRules

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Bridge MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {k : ℝ → X → X → ℝ} {σ : ℝ → ℝ}
    [FiniteDimensional ℝ V] {Q : Submodule ℤ V} [DiscreteTopology Q]
    {M : LocalFlats X Q} {a : X} {f : V → X} {x v w : V}

variable {ι : Type} [Fintype ι] {W : ι → V} {L H : Submodule ℤ V} {z ξ : V}

def liftedKernel (k : ℝ → X → X → ℝ) (a : X) (f : V → X) (W : ι → V)
    (t : ℝ) (x : V) : ℝ := ∑ i, k t a (f (x - W i))

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] [FiniteDimensional ℝ V]
    [DiscreteTopology Q] in
lemma CoverEstimates.slope (h : CoverEstimates M μ k σ a f)
    {t : ℝ} (ht : 0 < t) (hk : DifferentiableAt ℝ (liftedKernel k a f W t) x) :
    2*t * fderiv ℝ (liftedKernel k a f W t) x v =
      ∑ i, 2*t * velocity k (pathIn f x v (W i)) t a := by
  rw [← mul_sum]
  exact congrArg (2*t * ·) ((fixed_line hk v).unique
    (HasDerivAt.fun_sum (A := fun i s => k t a (pathIn f x v (W i) s))
    (fun i _ => ((h.semigroup _ _ _).diff t ht a 0).hasDerivAt)))

theorem Cutting.lifts (h : Cutting L H z ξ) (hn : ξ ≠ 0) (hq : Q ≤ H)
    (hξ : (2 : ℝ) • ξ ∈ Q) (hW : ∀ i, W i ∈ L) (i₀ : ι) (h₀ : W i₀ = 0)
    (hc : CoverEstimates M μ k σ a f)
    (hk : RegularKernel L (liftedKernel k a f W)) :
    (good L (liftedKernel k a f W)).Finite := by
  exact h.exclude hn hq hξ hW i₀ h₀
    (S := scale σ (‖cutPoint z ξ‖ ^ 2 / 2)) (fun t ht => mul_pos (hc.weight _ ht) (exp_pos _))
    (A := fun i t => k t a (pathIn f (cutPoint z ξ) (z-ξ) (W i) 0))
    (J := fun i t => 2*t * velocity k (pathIn f (cutPoint z ξ) (z-ξ) (W i)) t a)
    (fun i => hc.branch _ _ _) hk (fun t _ => by simp [liftedKernel,pathIn])
    (fun t ht => hc.slope ht ((hk.smooth _ ht).differentiable one_ne_zero _))

variable {Y : Type*} [MetricSpace Y] [Nonempty Y] {P : LocalFlats Y L}
  {K : ℝ → Y → Y → ℝ}

/-- The cover uses semigroup normalization. The sum can differ by a positive scalar
from the quotient heat kernel, for instance for probability volume. -/
structure QuotientHeat (P : LocalFlats Y L) (K : ℝ → Y → Y → ℝ)
    (M : LocalFlats X Q) (μ : Measure X) (k : ℝ → X → X → ℝ) (σ : ℝ → ℝ)
    (a : X) (f : V → X) (W : ι → V) : Prop where
  estimates : CoverEstimates M μ k σ a f
  regular : RegularKernel L (liftedKernel k a f W)
  periods : ∀ i, W i ∈ L
  zero : ∃ i, W i = 0
  profile : ∀ t, 0 < t → ∃ C : ℝ, 0 < C ∧
    P.Profile (fun p q => C * K t p q) (liftedKernel k a f W t)

theorem Cutting.metric (h : Cutting L H z ξ) (hn : ξ ≠ 0) (hq : Q ≤ H)
    (hξ : (2 : ℝ) • ξ ∈ Q) (hm : QuotientHeat P K M μ k σ a f W) :
    {t | 0 < t ∧ Decreases (K t)}.Finite := by
  obtain ⟨i,hi⟩ := hm.zero
  refine (h.lifts hn hq hξ hm.periods i hi hm.estimates hm.regular).subset ?_
  intro t ht
  obtain ⟨C,hC,hp⟩ := hm.profile t ht.1
  exact ⟨ht.1,hp.weak.mp (fun γ hg s hs u hu hsu =>
    mul_le_mul_of_nonneg_left (ht.2 γ hg hs hu hsu) hC.le)⟩
end
end PolarHeat
