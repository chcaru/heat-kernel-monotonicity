/-
The four positive-time conditions and the product induction rule.
-/
import PolarHeat.ProductRule
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.TFAE

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y]

def timesOf (K : ℝ → Y → Y → ℝ) := {t | 0 < t ∧ Decreases (K t)}

structure Classification (K : ℝ → Y → Y → ℝ) (listed : Prop) : Prop where
  positive : listed → ∀ t, 0 < t → StrictlyDecreases (K t)
  negative : ¬listed → (timesOf K).Finite

namespace Classification

variable {K : ℝ → Y → Y → ℝ} {A : Prop}

lemma unbounded_of_all (h : ∀ t, 0 < t → StrictlyDecreases (K t)) :
    ¬BddAbove (timesOf K) := by
  apply not_bddAbove_iff.mpr
  intro x
  obtain ⟨y,hy⟩ := exists_gt (max x 0)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hy
  exact ⟨y,⟨hb,strict_weak (h y hb)⟩,ha⟩

theorem equivalent (h : Classification K A) :
    List.TFAE [¬BddAbove (timesOf K), (timesOf K).Infinite,
      A, ∀ t, 0 < t → StrictlyDecreases (K t)] := by
  tfae_have 1 → 2 := fun h₁ h₂ => h₁ h₂.bddAbove
  tfae_have 2 → 3 := fun h₂ => by_contra fun hn => h₂ (h.negative hn)
  tfae_have 3 → 4 := h.positive
  tfae_have 4 → 1 := unbounded_of_all
  tfae_finish

theorem product [Nonempty Y] {P : MetricProduct Y X}
    {F : (i : ι) → ℝ → X i → X i → ℝ} {D : ι → Prop}
    (hf : ∀ t, 0 < t → P.Factorization (K t) (fun i => F i t))
    (hd : ∀ i, Classification (F i) (D i)) :
    Classification K (∀ i, D i) := by
  refine ⟨fun h t ht => (hf _ ht).strict.mpr (fun i => (hd i).positive (h i) t ht),?_⟩
  intro h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact ((hd i).negative hi).subset fun t ht =>
    ⟨ht.1,(hf t ht.1).weak.mp ht.2 i⟩

end Classification
end
end PolarHeat
