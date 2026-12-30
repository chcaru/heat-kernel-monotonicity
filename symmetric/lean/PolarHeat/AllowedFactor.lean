/-
Use the intrinsic Cartan classification to test one geometric factor.
-/
import PolarHeat.FlatSector
import PolarHeat.IntrinsicSufficiency
import PolarHeat.IntrinsicCartanOrder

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

def Allowed (Y : Type) [MetricSpace Y] := FlatPiece Y ∨ Round.Joint Y ∨ TableFactor Y

theorem Allowed.order [CompactSpace X] [Nonempty X] (h : Allowed X) : Dichotomy X True := by
  rcases h with a|b|c
  · exact a.order
  · exact b.order
  exact c.order

theorem Allowed.yes [CompactSpace X] [Nonempty X] (h : Allowed X) : Dichotomy X (Allowed X) := by
  simpa only [show Allowed X = True from eq_true h] using h.order

theorem Allowed.weaken [CompactSpace X] [Nonempty X] {A : Prop} (p : A → Allowed X)
    (d : Dichotomy X A) : Dichotomy X (Allowed X) := by
  obtain ⟨K,hk,h⟩ := d
  exact ⟨K,hk,fun a => (hk.classify a.order).positive trivial,
    fun hn => h.negative (fun e => hn (p e))⟩

theorem Realizes.allowed (r : Realizes X Q Λ) (hi : Irreducible X) (c : Cartan Q) :
    Dichotomy X (Allowed X) := by
  obtain ⟨B,_,_,_,_,_,h,⟨p⟩⟩ := r
  haveI := h.compact
  haveI := h.connected
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,K,k⟩ := h.kernel.1
  apply Allowed.weaken (A := c.Listed Λ)
  · intro he
    exact .inr (.inr ⟨hi,B,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,h,V,inferInstance,inferInstance,inferInstance,ι,inferInstance,Q,Λ,p,c,he⟩)
  exact ⟨K,h.canonical k,(p.order h k c).2.1,fun hn => ((p.cartan h k c).2 hn).1⟩

end
end PolarHeat.Riemann
