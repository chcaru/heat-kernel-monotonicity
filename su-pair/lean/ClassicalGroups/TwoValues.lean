/-
Every nonscalar critical tuple in a fixed neighborhood reduces to one oriented small block.
-/
import ClassicalGroups.Nearby

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {S : Finset (Fin n)} {F : Family n}

def ray (S : Finset (Fin n)) (r : ℝ) := r • center (step S).2

theorem center_block (s r : ℝ) (S : Finset (Fin n)) :
    center (atBlock S s r).2 = ray S r := by
  simp [ray,atBlock,origin,center_mul]

theorem ray_val (r : ℝ) (S : Finset (Fin n)) (i : Fin n) :
    ray S r i = r * ((if i ∈ S then (1:ℝ) else 0) - S.card/n) := by
  simp [ray,center,step_val]

theorem ray_gap (h : Cut S i j) (r : ℝ) :
    ray S r i - ray S r j = r := by
  simp [ray_val,h.hi,h.hj]
  ring

theorem center_gap (x : Vec n) (i j : Fin n) :
    center x i - center x j = x i - x j := by simp [center]

theorem Family.shift_critical (F : Family n) (z : E n) (s : ℝ) :
    F.Critical (z+s • total n) ↔ F.Critical z := by
  simp only [Critical,F.G_shift]

theorem Family.centered (F : Family n) (z : E n) :
    F.Critical z ↔ F.Critical (z.1,center z.2) := by
  rw [← F.shift_critical z (-(∑ i, z.2 i)/n)]
  have he : z + (-(∑ i, z.2 i)/n) • total n = (z.1,center z.2) := by
    apply Prod.ext
    · simp [total]
    simp [total,center,neg_div,sub_eq_add_neg]
  rw [he]

theorem block_iff (h : center z.2 = ray S r) :
    F.Critical z ↔ F.Critical (atBlock S z.1 r) := by
  rw [F.centered z,F.centered (atBlock _ _ _),center_block,h]
  simp [atBlock,origin]

def cell (x : Vec n) (i : Fin n) := univ.filter fun k => x k = x i

theorem cell_repr (h : Separated F z) (hc : F.Critical z) (hi : z.2 i ≠ z.2 j) :
    center z.2 = ray (cell z.2 i) (gap i j z) := by
  have he : z.2 = (gap i j z) • (step (cell z.2 i)).2 + z.2 j • (1:Vec n) := by
    funext k
    rcases h.two hc hi k with hk|hk
    · simp [gap,cell,step_val,hk]
    simp [gap,cell,step_val,hk,hi.symm]
  conv_lhs => rw [he,center_add,center_mul,center_mul,center_const (Fin.pos i),smul_zero,add_zero]
  rfl

theorem cell_sizes (h : Separated F z) (hc : F.Critical z) (hi : z.2 i ≠ z.2 j) :
    (cell z.2 i).card + (cell z.2 j).card = n := by
  have he : cell z.2 j = (cell z.2 i)ᶜ := by
    ext a
    rcases h.two hc hi a with e|e <;> simp [e,cell,hi,hi.symm]
  rw [he,card_add_card_compl,Fintype.card_fin]


theorem representation (h : Separated F z) (hc : F.Critical z) (hz : center z.2 ≠ 0) :
    ∃ (S : Finset (Fin n)) (r : ℝ), Small S ∧ oriented (balanced S) r ∧
      center z.2 = ray S r := by
  obtain ⟨i,j,hij⟩ : ∃ i j, z.2 i < z.2 j := by
    by_contra! hh
    apply hz
    funext i
    have he : z.2 = z.2 i • (1:Vec n) := by
      ext k; simpa using (le_antisymm (hh i k) (hh k i))
    rw [he,center_mul,center_const (Fin.pos i),smul_zero]
  have he := cell_sizes h hc hij.ne
  by_cases hs : 2*(cell z.2 i).card < n
  · refine ⟨cell z.2 i,gap i j z,⟨card_pos.mpr ⟨i,by simp [cell]⟩,hs.le⟩,
      ⟨sub_ne_zero.mpr hij.ne,?_⟩,cell_repr h hc hij.ne⟩
    simp [balanced,hs.ne]
  exact ⟨cell z.2 j,gap j i z,⟨card_pos.mpr ⟨j,by simp [cell]⟩,by omega⟩,
    ⟨sub_ne_zero.mpr hij.ne',fun _ => sub_pos.mpr hij⟩,cell_repr h hc hij.ne'⟩
end
end HeatKernel.FirstFoot.Branches
