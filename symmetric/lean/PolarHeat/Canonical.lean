/-
Intrinsic heat and the classification transport rules use only
metric spaces. The product may have any finite number of entries.
-/
import PolarHeat.ProductWalk
import PolarHeat.TimeQuantifiers

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {ι : Type} [Fintype ι] {Z : ι → Type} [∀ i, MetricSpace (Z i)]
    {K F : ℝ → X → X → ℝ} {A : Prop} {D : ι → Prop}


def Canonical (K : ℝ → X → X → ℝ) := @Walk.Heat X _ (borel X) K

def Dichotomy (X : Type) [MetricSpace X] (A : Prop) :=
  ∃ K, Canonical (X := X) K ∧ Classification K A

theorem Canonical.classify [CompactSpace X] (k : Canonical K)
    (h : Dichotomy X A) : Classification K A := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨H,p,a⟩ := h
  have e {t : ℝ} (ht : 0 < t) : K t = H t := Walk.Heat.unique k p ht
  constructor
  · intro ha t ht
    rw [e ht]
    exact a.positive ha t ht
  intro hn
  refine (a.negative hn).subset ?_
  rintro t ⟨ht,hm⟩
  exact ⟨ht,e ht ▸ hm⟩

theorem Dichotomy.product [Nonempty X] [CompactSpace X] [∀ i, CompactSpace (Z i)]
    (P : MetricProduct X Z) (h : ∀ i, Dichotomy (Z i) (D i)) :
    Dichotomy X (∀ i, D i) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  letI : ∀ i, MeasurableSpace (Z i) := fun i => borel _
  haveI : ∀ i, BorelSpace (Z i) := fun i => ⟨rfl⟩
  choose F hf hc using h
  have hk := Walk.tensor_heat P (F := F) hf
  exact ⟨_,hk,Classification.product (P := P) (F := F)
    (fun _ => Walk.factorization P hk (F := F) hf) hc⟩

theorem Dichotomy.transfer [Nonempty X] [CompactSpace X] (e : X ≃ᵢ Y) (h : Dichotomy Y A) : Dichotomy X A := by
  haveI := e.toHomeomorph.compactSpace
  let P : MetricProduct X (fun _ : Unit => Y) :=
    ⟨e.toEquiv.trans (Equiv.funUnique Unit Y).symm,by
      intro x y
      simp only [Fintype.sum_unique]
      exact (congrArg (· ^ 2) (e.dist_eq x y)).symm⟩
  simpa using Dichotomy.product P (D := fun _ => A) (fun _ => h)
end
end PolarHeat
