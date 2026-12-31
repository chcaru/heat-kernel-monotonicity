/-
Closed balls on the universal model are compact, including in the presence of Euclidean factors.
-/
import PolarHeat.IntrinsicUniversal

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

open Metric

theorem proper_of_iso {A B : Type} [MetricSpace A] [MetricSpace B] [ProperSpace B]
    (e : A ≃ᵢ B) : ProperSpace A where
  isCompact_closedBall x r := by
    have h := (isCompact_closedBall (e x) r).image e.symm.continuous
    rwa [e.symm.image_closedBall,e.symm_apply_apply] at h

theorem proper : ProperSpace m.Space := by
  let A := fun i => (m.leaf i).N
  haveI h (i : Index Q Λ) : ProperSpace (A i) := by
    by_cases he : i = flatIndex Q Λ
    · subst i
      obtain ⟨a,b⟩ := m.euclidean
      let f : (flatIndex Q Λ).val ≃ᵢ A (flatIndex Q Λ) :=
        ⟨Equiv.ofBijective _ ⟨a.injective,b⟩,a⟩
      exact proper_of_iso f.symm
    letI : CompactSpace (A i) := (m.curved_leaf he).2.1
    infer_instance
  constructor
  intro x r
  have hk := isCompact_pi_infinite (X:=A) (s:=fun i => closedBall (x i) r)
    (fun i => isCompact_closedBall _ _)
  apply (hk.image (PiLp.homeomorph 2 A).symm.continuous).of_isClosed_subset isClosed_closedBall
  intro y hy
  exact ⟨y.ofLp,fun i => (PiLp.dist_apply_le y x i).trans (mem_closedBall.mp hy),rfl⟩

end CompactModel

end
end PolarHeat.Riemann
