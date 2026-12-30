/-
Uniform approximation proves the intertwining identity for the entire invariant heat evolution.
-/
import PolarHeat.FiniteIntertwining

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {U W : ℝ → X → ℝ} {t r : ℝ} {f g : X → ℝ}

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V} {n : ι → ℕ}
    {σ : X → X ≃ᵢ X} {x : X} {φ : V → X} {T : V ≃ₗᵢ[ℝ] V}
    (b : PolarRestriction E σ x Q Λ φ)

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    (p : CentralForm Q Λ) (hn : Natural Q n) (d : Extra Q Λ n T)
    {q : V} [Fintype (Harmonic.group Q)] {F : V → ℂ}
    (P : Family Q Λ q)

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ] [CompactSpace X]
include b p hn d P

theorem PolarRestriction.intertwine (hq : Dynkin.Oriented Q q)
    (hu : Solution E U) (hw : Solution E W)
    (hf : Continuous (U 0)) (hg : Continuous (W 0))
    (hi : PoleInvariant σ x (U 0)) (hj : PoleInvariant σ x (W 0))
    (h : ∀ v, W 0 (φ v) = U 0 (φ (T v))) (ht : 0 ≤ t) (v : V) :
    W t (φ v) = U t (φ (T v)) := by
  apply eq_of_abs_sub_le_all
  intro ε hε
  let a := fun z => (U 0 (φ z) : ℂ)
  have H := b.restrict _ hf hi
  have ha : Continuous a := Complex.continuous_ofReal.comp H.cont
  obtain ⟨F,hF,he⟩ := P.uniform p hq ha
    (fun w z hz => congrArg Complex.ofReal (H.periodic w z hz))
    (fun g z => congrArg Complex.ofReal (H.weyl g z)) (half_pos hε)
  obtain ⟨U',W',hu',hw',he'⟩ := b.finite_intertwine p hn d P hF 1
  have hh (z) : |U 0 (φ z) - (F z).re| ≤ ε/2 := by
    simpa only [a,Complex.sub_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm (a z-F z)).trans (he z)
  have h₁ := b.contract hu hu'.solution hf hu'.continuous hi hu'.invariant
    (r := ε/2) (fun z => by rw [hu'.initial,one_mul]; exact hh z) ht (φ (T v))
  have h₂ := b.contract hw hw'.solution hg hw'.continuous hj hw'.invariant
    (r := ε/2) (fun z => by rw [hw'.initial,h,one_mul]; exact hh (T z)) ht (φ v)
  rw [he'] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end
end PolarHeat.Riemann
