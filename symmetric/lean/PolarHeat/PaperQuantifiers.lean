/-
The precise time quantifiers and the fixed geodesic assertion for paper 03.
-/
import PolarHeat.SymmetricManifold
import PolarHeat.TimeQuantifiers

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section


variable {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}

def Good (K : ℝ → X → X → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ ∀ γ : ℝ → X,
    (∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      dist (γ a) (γ b) = |a-b| * dist (γ 0) (γ 1)) →
    AntitoneOn (fun s => K t (γ 0) (γ s)) (Set.Icc (0:ℝ) 1)

def InfinitelyOften (K : ℝ → X → X → ℝ) : Prop :=
  ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, Good K (t n)

def ArbitrarilyLate (K : ℝ → X → X → ℝ) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, Good K (t n)

def Strict (K : ℝ → X → X → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, Segment γ → 0 < dist (γ 0) (γ 1) →
    StrictAntiOn (fun s => K t (γ 0) (γ s)) (Set.Icc (0:ℝ) 1)

def FixedRise (K : ℝ → X → X → ℝ) : Prop :=
  ∃ γ : ℝ → X, Geodesic (dist (γ 0) (γ 1)) γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun s => K t (γ 0) (γ s)) d 1

def Equivalent (K : ℝ → X → X → ℝ) (P : Prop) : Prop :=
  List.TFAE [ArbitrarilyLate K, Strict K, P, InfinitelyOften K]

lemma infinitely_iff : InfinitelyOften K ↔ (timesOf K).Infinite := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact (Set.infinite_range_of_injective ht).mono (Set.range_subset_iff.mpr h)
  intro h
  let t := Set.Infinite.natEmbedding _ h
  exact ⟨fun n => (t n).val,Subtype.val_injective.comp t.injective,fun n => (t n).property⟩

lemma late_iff : ArbitrarilyLate K ↔ ¬BddAbove (timesOf K) := by
  constructor
  · rintro ⟨t,ht,h⟩ ⟨T,hT⟩
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop T)).exists
    exact hn.not_ge (hT (show t n ∈ timesOf K from h n))
  intro h
  have hu (n : ℕ) : ∃ y ∈ timesOf K, (n:ℝ) < y := not_bddAbove_iff.mp h n
  choose t ht ht' using hu
  exact ⟨t,tendsto_atTop_mono (fun n => (ht' n).le) tendsto_natCast_atTop_atTop,ht⟩

lemma equivalent_of_tfae {P : Prop}
    (h : List.TFAE [¬BddAbove (timesOf K), (timesOf K).Infinite, P,
      ∀ t, 0 < t → StrictlyDecreases (K t)]) : Equivalent K P := by
  unfold Equivalent
  tfae_have 1 ↔ 2 := late_iff.trans (h.out 0 3)
  tfae_have 2 ↔ 3 := h.out 3 2
  tfae_have 3 ↔ 4 := (h.out 2 1).trans infinitely_iff.symm
  tfae_finish

lemma Equivalent.finite {P : Prop} (h : Equivalent K P) (hn : ¬P) :
    {t | Good K t}.Finite := by
  by_contra h'
  exact hn ((List.TFAE.out h 3 2).mp (infinitely_iff.mpr h'))

end
end PolarHeat.Riemann
