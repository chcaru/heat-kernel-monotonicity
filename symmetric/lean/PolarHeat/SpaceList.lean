/-
A list defined entirely by distances, periods and root multiplicities.
-/
import PolarHeat.MetricRoots
import PolarHeat.IrreducibleTheorem
import PolarHeat.FlatDichotomy
import PolarHeat.RoundArc

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


def CartanPiece (X : Type) [MetricSpace X] :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (ι : Type) (_ : Fintype ι)
    (R : ι → Factor V) (L : Submodule ℤ V) (_ : MetricRoots X R L) (c : Cartan R),
    CentralForm R L ∧ c.Listed L

def AllowedSpace (X : Type) [MetricSpace X] :=
  FlatPiece X ∨ Round.Joint X ∨ CartanPiece X

def SpaceList (X : Type) [MetricSpace X] :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Type) (_ : ∀ i, MetricSpace (Y i))
    (_ : MetricProduct X Y), ∀ i, AllowedSpace (Y i)

variable {α : Type} [Fintype α] {Y : α → Type} [∀ i, MetricSpace (Y i)]

lemma MetricProduct.factor_compact [Nonempty X] [CompactSpace X] (P : MetricProduct X Y)
    (i : α) : CompactSpace (Y i) := by
  have hc : Continuous (fun x => P.e x i) := (continuous_apply i).comp (Walk.project_continuous P)
  have hs : Function.Surjective (fun x => P.e x i) :=
    fun a => ⟨P.slice (Classical.arbitrary X) i a,P.coordinate _ _ _⟩
  exact hs.compactSpace hc

theorem MetricProduct.listed (P : MetricProduct X Y) (h : ∀ i, AllowedSpace (Y i)) : SpaceList X :=
  ⟨α,inferInstance,Y,inferInstance,P,h⟩
end
end PolarHeat
