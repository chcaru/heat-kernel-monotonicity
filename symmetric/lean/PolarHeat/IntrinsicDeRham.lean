/-
The distance product on a universal cover induces a diffeomorphism and a sum of the tangent metrics.
-/
import PolarHeat.SmoothDecomposition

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

namespace CompactModel
variable (m : CompactModel X Q Λ)

variable {Y : Type} [MetricSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

theorem decomposes (e : Y ≃ᵢ m.Space) : DeRham.Product F Y := by
  let A := fun i => (m.leaf i).N
  choose D a b c d f g h l u using m.piece_metric
  let P : MetricProduct Y A := ⟨e.toEquiv.trans (WithLp.equiv 2 _),fun x y => by
    rw [← e.dist_eq x y]
    exact MetricProduct.square _ _⟩
  let z := ProductMetric.diffeo (E:=F) (F:=D) P
  let j := flatIndex Q Λ
  exact ⟨Index Q Λ,inferInstance,j,A,fun i => (m.leaf i).metric,D,a,b,c,d,f,g,h,l,P.e,
    ⟨z.contMDiff_toFun,z.contMDiff_invFun,ProductMetric.tensors P⟩,P.pythagoras,
    fun i => (m.leaf i).simple,(u j).1 rfl,fun i => (u i).2⟩

end CompactModel

end
end PolarHeat.Riemann
