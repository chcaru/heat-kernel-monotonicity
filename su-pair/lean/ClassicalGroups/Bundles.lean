/-
Uniform rank indexing, pairwise disjointness and the branch distance laws.
-/
import ClassicalGroups.SheetData

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}

open MetricHeat

variable {g a : SU n}

variable {τ : ℝ}


def bundle (b : Fin n) (τ : ℝ) (L : ListOf F) (k : ℕ) (t : ℝ) :=
  {g : SU n | ∃ S, ∃ hs : Small S, S.card = k ∧ g ∈ members b (L S hs) (shiftTime τ t)}

variable {d e : ℕ}

theorem choose_size (h : 0 < d ∧ 2*d ≤ n) : ∃ S : Finset (Fin n), Small S ∧ S.card = d := by
  obtain ⟨S,_,he⟩ := exists_subset_card_eq
    (show d ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin];omega)
  exact ⟨S,by rwa [Small,he],he⟩

theorem allowed.size (h : allowed n d τ t) : 0 < d ∧ 2*d ≤ n :=
  ⟨h.1,h.2.elim And.right fun hi => hi.2.le⟩

theorem bundle_eq (b : Fin n) (ht : 0 < τ) (L : ListOf F) :
    ∀ᶠ t in 𝓝 τ, ∀ S, ∀ hs : Small S, allowed n S.card τ t →
      bundle b τ L S.card t = members b (L S hs) (shiftTime τ t) := by
  have hh : ∀ᶠ s in 𝓝 0, ∀ S, ∀ hs : Small S, ∀ T, ∀ ht : Small T,
      active (balanced S) s → active (balanced T) s →
      S.card = T.card → members b (L S hs) s = members b (L T ht) s := by
    simp only [Filter.eventually_all]
    intro S hs T ht
    filter_upwards [member_relation b (L S hs) (L T ht)] with s he
    exact fun ha hb => (he ha hb).1
  filter_upwards [lt_mem_nhds ht,(shift_limit ht).eventually hh] with t hp he
  intro S hs ha
  ext g
  refine ⟨?_,fun h => ⟨S,hs,rfl,h⟩⟩
  rintro ⟨T,hT,he',hg⟩
  rwa [he S hs T hT ((allowed_iff hp ht hs).mp ha)
    ((allowed_iff hp ht hT).mp (by rwa [he'])) he'.symm]

theorem bundle_disjoint (b : Fin n) (ht : 0 < τ) (L : ListOf F) :
    ∀ᶠ t in 𝓝 τ, ∀ d e : ℕ, allowed n d τ t → allowed n e τ t → d ≠ e →
      Disjoint (bundle b τ L d t) (bundle b τ L e t) := by
  have hh : ∀ᶠ s in 𝓝 0, ∀ S, ∀ hs : Small S, ∀ T, ∀ ht : Small T,
      active (balanced S) s → active (balanced T) s →
      S.card ≠ T.card → Disjoint (members b (L S hs) s) (members b (L T ht) s) := by
    simp only [Filter.eventually_all]
    intro S hs T ht
    filter_upwards [member_relation b (L S hs) (L T ht)] with s he
    exact fun ha hb => (he ha hb).2
  filter_upwards [lt_mem_nhds ht,(shift_limit ht).eventually hh] with t hp he
  intro d e hd he' hn
  apply Set.disjoint_left.mpr
  rintro g ⟨S,hs,rfl,hg⟩ ⟨T,hT,rfl,hg'⟩
  exact Set.disjoint_left.mp (he S hs T hT ((allowed_iff hp ht hs).mp hd)
    ((allowed_iff hp ht hT).mp he') hn) hg hg'


theorem bundle_data (h : Turning (heat b τ)) (ht : 0 < τ)
    (L : ListOf (heat b τ)) (V : Set (SU n)) (hv : V ∈ 𝓝 (scalar b 1)) :
    ∀ᶠ t in 𝓝 τ, ∀ k, allowed n k τ t →
      bundle b τ L k t ⊆ V ∧ ClassData b τ t k (bundle b τ L k t) := by
  have hh : ∀ᶠ t in 𝓝 τ, ∀ S, ∀ hs : Small S, allowed n S.card τ t →
      members b (L S hs) (shiftTime τ t) ⊆ V ∧
        ClassData b τ t S.card (members b (L S hs) (shiftTime τ t)) := by
    simp only [Filter.eventually_all]
    intro S hs
    filter_upwards [(shift_limit ht).eventually (class_in (L S hs) b V hv),class_data h ht L hs]
      with t hs he
    exact fun ha => ⟨hs,he ha⟩
  filter_upwards [hh,bundle_eq b ht L] with t hh he
  intro k hk
  obtain ⟨S,hs,rfl⟩ := choose_size hk.size
  rw [he _ hs hk]
  exact hh _ hs hk

theorem bundle_power (b : Fin n) (h : 0 < τ) (L : ListOf F)
    (hd : 0 < d ∧ 2*d ≤ n) :
    ∃ f : ℝ → ℝ, ∃ C > 0, Tendsto f (𝓝 τ) (𝓝 C) ∧ ∀ᶠ t in 𝓝 τ,
      allowed n d τ t → ∀ g ∈ bundle b τ L d t, MatrixHeat.distance (scalar b 1) g =
        (if 2*d = n then √(τ-t) else |t-τ|) * f t := by
  obtain ⟨S,hs,rfl⟩ := choose_size hd
  obtain ⟨f,C,hC,hf,hh⟩ := class_distance b (L S hs) h
  refine ⟨f,C,hC,hf,?_⟩
  filter_upwards [hh,bundle_eq b h L] with t ht he
  intro ha
  rwa [he _ hs ha]
end
end HeatKernel.FirstFoot.Branches
