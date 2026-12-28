/-
A conjugacy preserves the unordered multiplicities of a two-value spectrum.
-/
import ClassicalGroups.SameRank

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

variable {S T : Finset (Fin n)} {F : Family n} {x y : Vec n}

variable {b : Fin n} {X Y Z V W : Mat n} {U : unitary (Mat n)}


theorem generators (h : generator x ∈ Orbit (generator y)) :
    ∃ p : Sn n, ∀ i, x i = y (p i) := by
  obtain ⟨U,hU⟩ := h
  rw [ad_iff] at hU
  have hu : IsUnit U.val := ⟨⟨_,_,U.property.2,U.property.1⟩,rfl⟩
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [Matrix.det_apply'] at hd
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have ht := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp)
  refine ⟨p.symm,fun i => ?_⟩
  have hh : U.val i (p.symm i) ≠ 0 := by simpa using ht (p.symm i) (mem_univ _)
  have he := congrArg (fun A : Mat n => A i (p.symm i)) hU
  simp only [generator,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  rw [mul_comm (U.val i _)] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ nonzero_period (mul_right_cancel₀ hh he))

theorem size_cell (h : r ≠ 0) (i : Fin n) :
    cell (ray S r) i = if i ∈ S then S else Sᶜ := by
  ext j
  rw [cell,mem_filter,and_iff_right (mem_univ _),ray_val,ray_val,
    mul_right_inj' h,sub_left_inj]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi,hj]

theorem cell_perm (p : Sn n) (h : ∀ i, x i = y (p i)) (i : Fin n) :
    (cell x i).card = (cell y (p i)).card := by
  simp only [cell,card_filter,h]
  exact Equiv.sum_comp p (fun j => if y j = y (p i) then 1 else 0)

theorem orbit_size (hs : Small S) (ht : Small T) (hr : r ≠ 0) (hu : t ≠ 0)
    (h : r • axis S ∈ Orbit (t • axis T)) : S.card = T.card := by
  rw [← axis_ray,← axis_ray] at h
  obtain ⟨p,hp⟩ := generators h
  obtain ⟨i,hi⟩ := card_pos.mp hs.1
  have he := cell_perm p hp i
  rw [size_cell hr,size_cell hu,if_pos hi] at he
  split at he
  · exact he
  rw [card_compl,Fintype.card_fin] at he
  unfold Small at hs ht
  omega


theorem distinct (L : Law F S) (M : Law F T) (h : S.card ≠ T.card) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s → active (balanced T) s →
       Disjoint (sheet L s) (sheet M s) := by
  filter_upwards [L.critical,M.critical] with s hs ht
  intro hL hM
  apply Set.disjoint_left.mpr
  intro X hx hy
  have he : Orbit (L.r s • axis S) = Orbit (M.r s • axis T) :=
    (orbit_eq hx).symm.trans (orbit_eq hy)
  exact h (orbit_size L.small M.small (hs hL).1.1 (ht hM).1.1 (he ▸ orbit_self _))

theorem sheet_eq (L : Law F S) (M : Law F T) :
    ∀ᶠ s in 𝓝 0, active (balanced S) s → active (balanced T) s →
      ((S.card = T.card → sheet L s = sheet M s) ∧
      (S.card ≠ T.card → Disjoint (sheet L s) (sheet M s))) := by
  by_cases h : S.card = T.card
  · filter_upwards [same_law L M h] with s hs
    exact fun ha _ => ⟨fun _ => (hs ha).2,fun hh => False.elim (hh h)⟩
  filter_upwards [distinct L M h] with s hs
  exact fun ha hb => ⟨fun h' => False.elim (h h'),fun _ => hs ha hb⟩
end
end HeatKernel.FirstFoot.Branches
