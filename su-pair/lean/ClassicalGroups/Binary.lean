/-
Multiplicity, sorting and strict comparison of the distinct vertex levels.
-/
import ClassicalGroups.Conjugacy

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable {r : ℕ} {θ φ x y : Coord r}

def Binary (x : Coord r) := ∀ i, x i = 0 ∨ x i = 1

theorem binary_coords (h : ∀ i, sin (θ i) = 0) : Binary (coords θ) := by
  intro i
  have he := Real.sin_sq_add_cos_sq (θ i)
  rw [h,zero_pow (by decide : 2 ≠ 0),zero_add,sq_eq_one_iff] at he
  rcases he with h|h <;> simp [coords,point,h]

def ones (x : Coord r) := Fintype.card {i // x i = 1}

theorem ones_eq (h : Binary x) : ∑ i, x i = (ones x : ℝ) := by
  rw [ones,Fintype.card_subtype,← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rcases h i with e|e <;> simp [e]

theorem match_ones (he : ones x = ones y) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, x i = 1 ↔ y (σ i) = 1 := by
  let e := Fintype.equivOfCardEq he
  let f := Fintype.equivOfCardEq (show Fintype.card {i // ¬x i = 1} =
      Fintype.card {i // ¬y i = 1} by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,show
      Fintype.card {i // x i = 1} = Fintype.card {i // y i = 1} from he])
  refine ⟨Equiv.subtypeCongr e f,fun i => ?_⟩
  by_cases h : x i = 1
  · simpa [Equiv.subtypeCongr,h] using (e ⟨i,h⟩).property
  · simpa [Equiv.subtypeCongr,h] using (f ⟨i,h⟩).property

theorem reorder (hx : Binary x) (hy : Binary y) (he : ones x = ones y) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, x i = y (σ i) := by
  obtain ⟨σ,h⟩ := match_ones he
  refine ⟨σ,fun i => ?_⟩
  rcases hx i with a|a
  · exact a.trans ((hy _).resolve_right (fun b => zero_ne_one (a.symm.trans ((h i).mpr b)))).symm
  · exact a.trans ((h i).mp a).symm

theorem ones_le (x : Coord r) : ones x ≤ r :=
  (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

def vertex (r k : ℕ) : Coord r := fun i => if i.val < k then 1 else 0

theorem vertex_binary (r k : ℕ) : Binary (vertex r k) := by
  intro i
  unfold vertex
  split <;> simp

theorem ones_vertex {k : ℕ} (h : k ≤ r) : ones (vertex r k) = k := by
  rw [ones,Fintype.card_subtype]
  obtain h|rfl := h.lt_or_eq
  · rw [show (univ.filter fun i => vertex r k i = 1) = Iio (⟨k,h⟩ : Fin r) by
      ext i
      simp [vertex,Fin.lt_def]]
    exact Fin.card_Iio _
  simp [vertex]

theorem vertex_value (G : Family) {t : ℝ} (ht : 0 < t) (hx : Binary x) :
    G.radial t x = G.radial t (vertex r (ones x)) := by
  obtain ⟨σ,h⟩ := reorder hx (vertex_binary r _) (ones_vertex (ones_le x)).symm
  exact (congrArg (G.radial t) (show x = vertex r (ones x) ∘ σ from funext h)).trans (G.radial_symmetric ht _ σ)

theorem vertex_order (G : Family) {t : ℝ} (ht : 0 < t) :
    StrictMonoOn (fun k => G.radial t (vertex r k)) (Set.Iic r) := by
  intro k _ l hl hkl
  have hx : 0 ≤ vertex r k := fun i => by simp [vertex]; split <;> simp
  apply G.radial_strict ht hx
  refine lt_of_le_of_ne (fun i => ?_) ?_
  · simp only [vertex]
    split_ifs <;> norm_num
    omega
  · intro h
    have he := congrArg ones h
    rw [ones_vertex (hkl.le.trans hl),ones_vertex hl] at he
    exact hkl.ne he

end Family
end
end HeatKernel.ClassicalGroups
