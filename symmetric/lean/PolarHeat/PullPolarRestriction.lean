/-
Polar integration, extension and differential operators are independent of all choices in the flat presentation.
-/
import PolarHeat.MatchedJacobian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Harmonic
variable {σ : X → X ≃ᵢ X} {x : X} {φ : V → X}

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {κ : Type} [Fintype κ] {P : κ → Factor W} {L : Submodule ℤ W}
    {A : V ≃ₗᵢ[ℝ] W} {ψ : W → X}

open JacobiFrame

theorem PolarRestriction.pull (d : PolarRestriction E σ x P L ψ)
    (r : RootMatch Q P A) (c : ∀ v, v ∈ Λ ↔ A v ∈ L) :
    PolarRestriction E σ x Q Λ (ψ ∘ A) := by
  have he (u : X → ℝ) (f : V → ℝ) : u ∘ (ψ ∘ A) = f ↔ u ∘ ψ = f ∘ A.symm := by
    constructor
    · rintro rfl
      ext y
      simp
    rintro hh
    ext v
    simpa using congrFun hh (A v)
  have ht := RootMatch.backwards c
  refine ⟨fun u hu hi => r.transport_flat c (d.restrict _ hu hi),?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,⟨hc,hi,hp'⟩,hm⟩ := d.extend _ (r.symm.transport_flat ht hp)
    exact ⟨u,⟨hc,hi,(he _ _).mpr hp'⟩,fun v hv => hm _
      ⟨hv.1,hv.2.1,(he _ _).mp hv.2.2⟩⟩
  · intro u hu hi
    rw [d.smooth u hu hi]
    refine ⟨fun hd => hd.comp A.contDiff,fun hd => ?_⟩
    convert hd.comp A.symm.contDiff using 1
    ext y
    simp
  · intro u hu hi
    obtain ⟨hd,hh⟩ := d.operator u hu hi
    refine ⟨hd.comp A.contDiff,fun v hv => ?_⟩
    exact (hh _ (r.free hv)).trans (r.operator hd v).symm
  · intro t p hp
    obtain ⟨u,⟨hc,hi,hu,hp'⟩,hm⟩ := d.eigen _ _ (r.symm.transport_eigen ht hp)
    exact ⟨u,⟨hc,hi,hu,(he _ _).mpr hp'⟩,fun v hv => hm _
      ⟨hv.1,hv.2.1,hv.2.2.1,(he _ _).mp hv.2.2.2⟩⟩
  intro _ _ μ hv _ _ ν _ B b n hn
  letI := borel W
  haveI : BorelSpace W := ⟨rfl⟩
  haveI := Measure.isProbabilityMeasure_map (μ := ν) A.continuous.aemeasurable
  have hj : (∫ y, jac P (n ∘ r.index.symm) y ∂ν.map A) = ∫ v, jac Q n v ∂ν := by
    simpa using r.map_jacobian (ν := ν) n (fun _ => 1)
  obtain ⟨hz,hu⟩ := d.volume μ hv (ν.map A) _ (RootMatch.map_average c b) _ (r.dimensions hn)
  rw [hj] at hz hu
  refine ⟨hz,fun u hc hi => ?_⟩
  exact (r.map_jacobian (ν := ν) n (u ∘ ψ)).symm.trans (hu u hc hi)
end
end PolarHeat.Riemann
