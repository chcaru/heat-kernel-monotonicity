/-
Extract the actual periods of a positive connected or Euclidean sector.
-/
import PolarHeat.DiagonalPeriods
import PolarHeat.IntrinsicClassification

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

theorem Realizes.flat_periods [IsEmpty ι] (r : Realizes X Q Λ) :
    Dichotomy X (FlatList Λ) := by
  obtain ⟨B,_,_,_,_,_,h,⟨p⟩⟩ := r
  haveI := h.compact
  haveI := h.connected
  obtain ⟨hd,hf,⟨e⟩⟩ := p.empty_roots h
  exact flat_dichotomy e

theorem Realizes.block_periods (r : Realizes X Q Λ) (hc : RootConnected Q) :
    ∃ A : Prop, Dichotomy X A ∧ (A → FlatList Λ) := by
  obtain ⟨c⟩ := r.entry hc
  have hq := r.central
  obtain ⟨B,_,_,_,_,_,h,⟨p⟩⟩ := r
  haveI := h.compact
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,K,k⟩ := h.kernel.1
  exact ⟨c.Listed Λ,⟨K,h.canonical k,(p.order h k c).2.1,
    fun hn => ((p.cartan h k c).2 hn).1⟩,fun hl => (c.positive hq hl).flat_list⟩

theorem Realizes.periods_in {S : Submodule ℝ V} (hc : CentralForm Q Λ)
    (he : S = (curved Q)ᗮ ∨ ∃ i, S = block Q i)
    (r : Realizes X (rootsIn Q S) (periodsIn Λ S)) :
    ∃ A : Prop, Dichotomy X A ∧ (A → FlatList (within Λ S)) := by
  rcases he with he | ⟨i,rfl⟩
  · haveI : IsEmpty (Members Q S) := ⟨fun i => by
      have hx := he.le (show (Q i.1).a ∈ S from i.2)
      exact hc.nonzero i.1 (inner_self_eq_zero.mp
        (hx _ (Submodule.subset_span (Set.mem_range_self i.1))))⟩
    exact ⟨_,r.flat_periods,within_list⟩
  obtain ⟨A,h,hA⟩ := r.block_periods (connected_block hc.nonzero i)
  exact ⟨A,h,fun h => within_list (hA h)⟩

end
end PolarHeat.Riemann
