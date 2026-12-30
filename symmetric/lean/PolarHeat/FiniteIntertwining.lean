/-
Transport finite sums of spherical eigenfunctions with their classical heat solutions.
-/
import PolarHeat.ExtraOperator
import PolarHeat.InvariantMode
import PolarHeat.OrbitalDensity
import PolarHeat.SpectralFamily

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

include b p hn d in
theorem PolarRestriction.finite_intertwine (hF : F ∈ P.span) (c : ℂ) :
    ∃ U W, FromFlat E σ x φ (fun v => (c * F v).re) U ∧
      FromFlat E σ x φ (fun v => (c * F (T v)).re) W ∧ ∀ t v, W t (φ v) = U t (φ (T v)) := by
  induction hF using Submodule.span_induction generalizing c with
  | mem F h =>
    obtain ⟨v,hv,rfl⟩ := h
    have he : ComplexEigen Q Λ (rate (Harmonic.energy Q v)) (c • P.poly v) :=
      (eigenspace _ _ _).smul_mem c (P.member p hv)
    obtain ⟨U,hu,au⟩ := b.mode he.1
    obtain ⟨W,hw,aw⟩ := b.mode (d.eigen p hn he.1)
    exact ⟨U,W,hu,hw,fun t z => (aw t z).trans (au t (T z)).symm⟩
  | zero =>
    simp only [Pi.zero_apply,mul_zero,Complex.zero_re]
    exact ⟨_,_,FromFlat.zero,FromFlat.zero,fun _ _ => rfl⟩
  | add A B _ _ ha hb =>
    obtain ⟨U₁,W₁,hu₁,hw₁,he₁⟩ := ha c
    obtain ⟨U₂,W₂,hu₂,hw₂,he₂⟩ := hb c
    simp only [Pi.add_apply,mul_add,Complex.add_re]
    exact ⟨_,_,hu₁.plus hu₂,hw₁.plus hw₂,fun t v => congrArg₂ (· + ·) (he₁ t v) (he₂ t v)⟩
  | smul a A _ ha =>
    simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using ha (c*a)

end
end PolarHeat.Riemann
