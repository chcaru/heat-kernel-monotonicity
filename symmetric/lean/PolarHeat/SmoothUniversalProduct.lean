/-
The de Rham factors of every smooth universal cover, with intrinsic distance and no separate completeness or compactness requirement upstairs.
-/
import PolarHeat.SmoothUniversalComparison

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

open Deck

attribute [local instance] CompactModel.metric MarkedProduct.metric UniversalLeaf.metric
open CompactModel

variable (s : Symmetric E X)
include s

variable {Y : Type} [MetricSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

include F

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)] in
theorem Symmetric.universal_model [SimplyConnectedSpace Y]
    {p : Y → X} (c : LocalCover p) (o : Y) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (m : CompactModel X P L)
      (e : Y ≃ᵢ m.Space), e o = m.chart 0 ∧ ∀ y, m.map (e y) = p y := by
  obtain ⟨W,a,b,d,J,f,P,L,m,h,_⟩ := s.universal_at (p o)
  exact ⟨W,a,b,d,J,f,P,L,m,m.matches_origin (F:=F) s c o h⟩

theorem Symmetric.de_rham [SimplyConnectedSpace Y] {p : Y → X} (c : LocalCover p) :
    DeRham.Product F Y := by
  obtain ⟨W,a,b,d,J,f,P,L,m,e,_⟩ := s.universal_model (F:=F) c (Classical.arbitrary Y)
  exact m.decomposes e

end
end PolarHeat.Riemann
