/-
The critical locus near a noncentral solution is its single compact orbit.
-/
import ClassicalGroups.NormalChart

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


theorem orbit_compact (hn : 0 < n) (X : Mat n) : IsCompact (Orbit X) := by
  letI := Weyl.unitary_compact hn
  have he : Orbit X = Set.range (fun U : unitary (Mat n) => ad U X) := by
    ext Y
    exact exists_congr fun _ => eq_comm
  rw [he]
  exact isCompact_range (by simp only [ad_eq]; fun_prop)

theorem contains_sheet (L : Law F S) {p : ℝ × Mat n → Prop} (h : ∀ᶠ z in 𝓝 0, p z) :
    ∀ᶠ s in 𝓝 0, ∀ X ∈ sheet L s, p (s,X) := by
  change ∀ᶠ z in 𝓝 ((0:ℝ),(0:Mat n)), p z at h
  rw [nhds_prod_eq,Filter.eventually_prod_iff] at h
  obtain ⟨_,hs,_,hx,he⟩ := h
  filter_upwards [hs,sheet_small L hx] with s hv hh
  exact fun X hy => he hv (hh X hy)

theorem single_sheet (L : ListOf F) (hs : Small S) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s → ∀ X ∈ sheet (L S hs) s, ∀ᶠ Y in 𝓝 X,
      Listed L s Y ↔ Y ∈ sheet (L S hs) s := by
  have hh : ∀ᶠ s in 𝓝 0, ∀ T, ∀ ht : Small T, active (balanced S) s → active (balanced T) s →
      ((S.card = T.card → sheet (L S hs) s = sheet (L T ht) s) ∧
       (S.card ≠ T.card → Disjoint (sheet (L S hs) s) (sheet (L T ht) s))) := by
    simp only [Filter.eventually_all]
    exact fun _ _ => sheet_eq _ _
  filter_upwards [hh,(L S hs).critical] with s he hc
  intro ha X hx
  have hn : X ≠ 0 := by
    rintro rfl
    exact sheet_zero _ (hc ha).1.1 hx
  have hf : ∀ᶠ Y in 𝓝 X, ∀ T, ∀ ht : Small T, active (balanced T) s → S.card ≠ T.card →
      Y ∉ sheet (L T ht) s := by
    simp only [Filter.eventually_all]
    intro T ht hb hd
    have hi : X ∉ sheet (L T ht) s := Set.disjoint_left.mp ((he T ht ha hb).2 hd) hx
    obtain ⟨i,_,_⟩ := hs.cut
    exact (orbit_compact (Fin.pos i) _).isClosed.isOpen_compl.mem_nhds hi
  filter_upwards [hf,eventually_ne_nhds hn] with Y hy hy'
  refine ⟨?_,fun h => Or.inr ⟨S,hs,ha,h⟩⟩
  rintro (h|⟨T,ht,hb,h⟩)
  · exact False.elim (hy' h)
  by_cases hd : S.card = T.card
  · rwa [(he T ht ha hb).1 hd]
  exact False.elim (hy T ht hb hd h)


theorem near_locus (h : Turning (heat b t)) (L : ListOf (heat b t)) (hs : Small S) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s → ∀ X ∈ sheet (L S hs) s, ∀ᶠ Y in 𝓝 X,
      Y ∈ (centralHeat b t s).locus ↔ Y ∈ Orbit X := by
  filter_upwards [single_sheet L hs,contains_sheet (L S hs) (matrix_list h L).eventually_nhds]
    with s he hh
  intro ha X hx
  have hc : Tendsto (fun Y : Mat n => (s,Y)) (𝓝 X) (𝓝 (s,X)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [he ha X hx,hc.eventually (hh X hx)] with Y hy hh'
  rw [orbit_eq hx]
  exact hh'.trans hy

theorem orbit_bott (h : Turning (heat b t)) (L : ListOf (heat b t)) (hs : Small S) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s → ∀ X ∈ sheet (L S hs) s,
      Normal (centralHeat b t s) X (index n S.card s) ∧
      Adapted (centralHeat b t s) X (centralHeat b t s).locus := by
  filter_upwards [(L S hs).point h,near_locus h L hs] with s hp he
  intro ha X hx
  have hc := hp ha
  exact ⟨hc.normal.conj hx,(hc.local_chart.conj hx).localize ((he ha X hx).mono fun _ h => h.symm)⟩
end
end HeatKernel.FirstFoot.Branches
