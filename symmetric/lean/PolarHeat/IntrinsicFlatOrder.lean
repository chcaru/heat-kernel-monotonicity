/-
Intrinsic order on maximal flats, for canonical kernels and every smooth realization.
-/
import PolarHeat.ConjugateFlats
import PolarHeat.TorusClaim
import PolarHeat.RestrictedFlatLists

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
    (q : Restricted E X Q Λ) (s : Symmetric E X)

open Deck

/-- Strict decrease for the intrinsic heat kernel on the flat, in every isometric
smooth realization. The metric formulation includes existence and every canonical kernel. -/
def IntrinsicFlatOrder (Z : Type) [MetricSpace Z] : Prop :=
  (∃ K, Canonical (X := Z) K) ∧ (∀ K, Canonical (X := Z) K → Strict K) ∧
  ∀ {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {Y : Type} [MetricSpace Y] [ChartedSpace B Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,B) y)],
    Symmetric B Y → (Y ≃ᵢ Z) → ForHeat B Y Strict

def AllFlats (Z : Type) [MetricSpace Z] : Prop :=
  (∃ S : Set Z, MaximalFlat S) ∧ ∀ S : Set Z, MaximalFlat S → IntrinsicFlatOrder S

theorem intrinsic_flat_order {Z : Type} [MetricSpace Z] (h : FlatPiece Z) :
    IntrinsicFlatOrder Z := by
  obtain ⟨W,_,_,_,L,_,_,hl,⟨e⟩⟩ := h
  haveI := FlatLaw.compact L
  haveI : CompactSpace Z := e.symm.toHomeomorph.compactSpace
  haveI : Nonempty Z := ⟨e.symm 0⟩
  obtain ⟨K,hk,_⟩ := flat_dichotomy e
  refine ⟨⟨K,hk⟩,fun _ hu => (hu.classify (flat_dichotomy e)).positive hl,?_⟩
  intro B _ _ _ Y _ _ _ hy g
  obtain ⟨he,ha⟩ := (torus_all L).2 hy (g.trans e)
  exact ⟨he,fun μ K k => ((ha μ K k).1.out 2 1).mp hl⟩

end
end PolarHeat.Riemann
