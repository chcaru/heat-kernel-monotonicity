/-
The flat sector is a genuine flat torus. Its classification follows for all period lattices.
-/
import PolarHeat.EmptyRoots
import PolarHeat.IntrinsicProduct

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

theorem Realizes.central (r : Realizes X Q Λ) : CentralForm Q Λ := by
  obtain ⟨B,_,_,_,_,_,h,⟨p⟩⟩ := r
  obtain ⟨_,_,_,hc,_⟩ := p.presentation h
  exact hc.central

theorem Realizes.flat [IsEmpty ι] (r : Realizes X Q Λ) : Dichotomy X (FlatPiece X) := by
  obtain ⟨B,_,_,_,_,_,h,⟨p⟩⟩ := r
  haveI := h.compact
  haveI := h.connected
  obtain ⟨hd,hf,⟨e⟩⟩ := p.empty_roots h
  obtain ⟨K,hk,ht⟩ := flat_dichotomy e
  exact ⟨K,hk,fun u => (hk.classify u.order).positive trivial,fun hn =>
    ht.negative (fun u => hn ⟨V,inferInstance,inferInstance,inferInstance,Λ,hd,hf,u,⟨e⟩⟩)⟩

theorem Realizes.euclidean {S : Submodule ℝ V} (hc : CentralForm Q Λ)
    (he : S = (curved Q)ᗮ) (r : Realizes X (rootsIn Q S) (periodsIn Λ S)) :
    Dichotomy X (FlatPiece X) := by
  haveI : IsEmpty (Members Q S) := ⟨fun i => by
    have hx := he.le (show (Q i.1).a ∈ S from i.2)
    exact hc.nonzero i.1 (inner_self_eq_zero.mp
      (hx _ (Submodule.subset_span (Set.mem_range_self i.1))))⟩
  exact r.flat

end
end PolarHeat.Riemann
