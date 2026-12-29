/-
Semigroup and regular estimates that apply to compact covers with
arbitrary flat and curved factors. No assertion about general ties.
-/
import PolarHeat.Alcove
import PolarHeat.LogDerivative
import PolarHeat.PrincipalSheet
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

def pathIn (f : V → X) (x v w : V) (s : ℝ) := f (x + s • v - w)

structure SheetEstimates (M : LocalFlats X Q) (μ : Measure X) (k : ℝ → X → X → ℝ)
    (σ : ℝ → ℝ) (a : X) (f : V → X) : Prop where
  chart : f ∈ M.charts a
  weight : ∀ t, 0 < t → 0 < σ t
  semigroup : ∀ x v w, Bridge.Semigroup μ k (pathIn f x v w)
  upper : ∀ x v w, Upper k (pathIn f x v w)
  localBounds : ∀ y, LocalBounds μ k σ a y
  half : ∀ x v w, HalfDerivative k a (pathIn f x v w)
  regular : ∀ y, ExtendsPast a y → ∃ P : ℝ, Tendsto
    (fun t => scale σ (energy a y) t * k t a y) (𝓝[>] 0) (𝓝 P)

namespace SheetEstimates

variable (h : SheetEstimates M μ k σ a f)
include h

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] [FiniteDimensional ℝ V]
    [DiscreteTopology Q] in
lemma value (x v w : V) : energy a (pathIn f x v w 0) = cost Q w x := by
  simp [energy,pathIn,M.distance h.chart,cost]

omit [FiniteDimensional ℝ V] [DiscreteTopology Q] in
lemma limit {d : ℝ} (hd : HasDerivAt (fun s : ℝ => cost Q w (x + s • v)) d 0) :
    Tendsto (fun t => (2*t * velocity k (pathIn f x v w) t a) / k t a (pathIn f x v w 0))
      (𝓝[>] 0) (𝓝 (-d)) := by
  obtain ⟨γ,hγ,h₀,h₁⟩ := M.joining a (pathIn f x v w 0)
  have hm := segment_mid hγ
  rw [h₀,h₁] at hm
  apply log_derivative (h.semigroup _ _ _) (h.upper _ _ _) (h.localBounds _) ⟨_,hm⟩ (h.half _ _ _)
  simpa only [energy,pathIn,M.distance h.chart,cost] using hd

theorem sheet (x v w : V) : SheetLaw Q w x v
    (fun t => k t a (pathIn f x v w 0)) (fun t => 2*t * velocity k (pathIn f x v w) t a)
    (scale σ (‖x‖ ^ 2 / 2)) := by
  let c := pathIn f x v w
  have hk := h.semigroup x v w
  have hl := h.localBounds (c 0)
  refine ⟨fun t ht => hk.pos t ht _ _,fun he =>
    (h.upper x v w).far (he.trans_eq (h.value _ _ _).symm) (hl.size.mono fun _ e => e.2),
    ?_,fun _ _ hd => h.limit hd⟩
  · intro he hs
    obtain ⟨u,hu⟩ := hs.exists
    have hd := cost_derivative (v := v) (b := ⟪x-(w+u),v⟫)
      (fun q (hq : Nearest Q (x-w) q) => by rw [hs.unique hq hu])
    have ho : ExtendsPast a (c 0) := by
      simpa [c,pathIn] using LocalFlats.off_cut h.chart hs
    obtain ⟨P,hP⟩ := h.regular _ ho
    rw [h.value x v w, he] at hP
    refine ⟨P,P * (-⟪x-(w+u),v⟫),hP,(hP.mul (h.limit hd)).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mul_assoc,mul_div_cancel₀ _ (hk.pos t ht _ _).ne']

end SheetEstimates

variable {ι : Type} [Fintype ι] {W : ι → V} {L H : Submodule ℤ V} {z ξ : V}

def liftedKernel (k : ℝ → X → X → ℝ) (a : X) (f : V → X) (W : ι → V)
    (t : ℝ) (x : V) : ℝ := ∑ i, k t a (f (x - W i))

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] [FiniteDimensional ℝ V]
    [DiscreteTopology Q] in
lemma SheetEstimates.slope (h : SheetEstimates M μ k σ a f)
    {t : ℝ} (ht : 0 < t) (hk : DifferentiableAt ℝ (liftedKernel k a f W t) x) :
    2*t * fderiv ℝ (liftedKernel k a f W t) x v =
      ∑ i, 2*t * velocity k (pathIn f x v (W i)) t a := by
  rw [← mul_sum]
  exact congrArg (2*t * ·) ((fixed_line hk v).unique
    (HasDerivAt.fun_sum (A := fun i s => k t a (pathIn f x v (W i) s))
    (fun i _ => ((h.semigroup _ _ _).diff t ht a 0).hasDerivAt)))
end
end PolarHeat
