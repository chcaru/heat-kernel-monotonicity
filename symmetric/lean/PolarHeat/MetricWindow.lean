/-
A regular region for transplantation of smooth compactly supported functions.
-/
import PolarHeat.ParameterInverse
import PolarHeat.CutoffBounds

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

/-- A smooth injective region on which the chosen global positive tensor
is the exponential metric. The tensor may be modified outside this region. -/
structure Window (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (φ : T → X) (g : T → Form T) (U : Set T) : Prop where
  domain : IsOpen U
  origin : 0 ∈ U
  smooth : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ
  one : Set.InjOn φ U
  dim : Module.finrank ℝ T = Module.finrank ℝ E
  normalized : Normalized g
  pull : Set.EqOn g (induced E φ) U
  radial : ∀ a ∈ U, g a a = innerSL ℝ a
  distance : ∀ a ∈ U, dist (φ a) (φ 0) = ‖a‖

namespace Window

open scoped Classical

def push (φ : T → X) (U : Set T) (f : ℝ → T → ℝ) (t : ℝ) (x : X) :=
  if x ∈ φ '' U then f t (Function.invFunOn φ U x) else 0

variable (w : Window E φ g U)
include w

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem value (ha : a ∈ U) (f : ℝ → T → ℝ) (t : ℝ) :
    push φ U f t (φ a) = f t a := by
  rw [push,if_pos (Set.mem_image_of_mem _ ha),w.one.leftInvOn_invFunOn ha]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem regular (ha : a ∈ U) : Parameters.Regular E φ a := by
  apply Parameters.regular_of_positive w.smooth w.dim
  rw [← w.pull ha]
  exact w.normalized.positive _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem off (c : Truncation χ) (hf : ∀ t y, y ∉ tsupport χ → f t y = 0)
    (hx : x ∉ φ '' U) (hs : tsupport χ ⊆ U) :
    ∀ᶠ y in 𝓝 x, ∀ t, push φ U f t y = 0 := by
  have hh := ((show IsCompact (tsupport χ) from c.compact).image w.smooth.continuous).isClosed
  have he : x ∉ φ '' tsupport χ := fun h => hx (Set.image_mono hs h)
  filter_upwards [hh.isOpen_compl.mem_nhds he] with y hy t
  by_cases hm : y ∈ φ '' U
  · obtain ⟨v,hv,rfl⟩ := hm
    rw [w.value hv]
    exact hf t v (fun h => hy (Set.mem_image_of_mem _ h))
  rw [push,if_neg hm]
end Window
end
end PolarHeat.Riemann
