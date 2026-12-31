/-
Flatten a finite product of finite metric products over the dependent sum of the index sets.
-/
import PolarHeat.FiniteMetricFactors

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

variable {ι : Type} [Fintype ι] {X : Type} [MetricSpace X]
    {Y : ι → Type} [∀ i, MetricSpace (Y i)]

theorem flatten {P : ∀ Z : Type, [MetricSpace Z] → Prop} (p : MetricProduct X Y)
    (h : ∀ i, Factors P (Y i)) : Factors P X := by
  choose κ k A m f b using h
  let e := (p.e.trans (Equiv.piCongrRight fun i => (f i).e)).trans (Equiv.piCurry A).symm
  refine ⟨Sigma κ,inferInstance,fun x => A x.1 x.2,fun x => m x.1 x.2,
    ⟨e,?_⟩,fun x => b x.1 x.2⟩
  intro x y
  rw [p.pythagoras,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => (f i).pythagoras _ _
end FlatBlocks
end
end PolarHeat
