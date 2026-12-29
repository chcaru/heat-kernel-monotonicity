/-
Metrics of the joint quotient and of the individual quotients, all
computed before any test for independence of deck translations.
-/
import PolarHeat.IndependentPeriods
import PolarHeat.MetricDescent

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {X : Type*} [MetricSpace X] {Y : Piece R L → Type*}
    [∀ i, MetricSpace (Y i)]


/-- A point upstairs has one coordinate per group of factors. 'cost'
is the squared distance in that group to a translated lift. Only
translations in L are used. The joint quotient uses the same element
of L in every summand. The individual quotient uses those supported
in that piece. -/
structure ProductCover (X : Type*) [MetricSpace X] (R : ι → Factor V) (L : Submodule ℤ V)
    (Y : Piece R L → Type*) [∀ i, MetricSpace (Y i)] where
  up : Piece R L → Type
  joint : (∀ i, up i) → X
  onto : Function.Surjective joint
  factor : ∀ i, up i → Y i
  surj : ∀ i, Function.Surjective (factor i)
  cost : ∀ i, up i → up i → V → ℝ
  depends : ∀ i a b z w, z ∈ L → w ∈ L → Same i.val z w → cost i a b z = cost i a b w
  distance : ∀ a b, IsLeast ((fun z => ∑ i,cost i (a i) (b i) z) '' (L : Set V))
    (dist (joint a) (joint b) ^ 2)
  localDistance : ∀ i a b, IsLeast (cost i a b '' (within L i.val : Set V))
    (dist (factor i a) (factor i b) ^ 2)

namespace ProductCover
variable (h : ProductCover X R L Y) (d : Decomposition R L)
include h d

lemma exact (a b : ∀ i,h.up i) :
    dist (h.joint a) (h.joint b)^2 =
      ∑ i, dist (h.factor i (a i)) (h.factor i (b i))^2 := by
  have hv := h.distance a b
  apply le_antisymm
  · choose z hz he using fun i => (h.localDistance i (a i) (b i)).1
    obtain ⟨hm,ht⟩ := d.combine (z := z) hz
    apply hv.2
    refine ⟨_,hm,?_⟩
    exact sum_congr rfl fun i _ =>
      (h.depends _ _ _ _ _ hm (hz i).1 (ht i)).trans (he i)
  obtain ⟨z,hz,he⟩ := hv.1
  rw [← he]
  apply sum_le_sum
  intro i _
  obtain ⟨w,hw,ht⟩ := d.project hz i
  apply (h.localDistance i (a i) (b i)).2
  exact ⟨_,hw,(h.depends _ _ _ _ _ hz hw.1 ht).symm⟩

theorem product : Nonempty (MetricProduct X Y) := by
  have hs : Function.Surjective (fun a : ∀ i, h.up i => fun i => h.factor i (a i)) := by
    intro b
    choose a ha using fun i => h.surj i (b i)
    exact ⟨a,funext ha⟩
  obtain ⟨P,_⟩ := MetricProduct.quotient h.joint _ h.onto hs (h.exact d)
  exact ⟨P⟩

end ProductCover
end
end PolarHeat.Deck
