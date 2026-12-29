/-
The triangular lattice. Its last mirror fixes the first period and
interchanges the other two vertices adjacent to that period.
-/
import PolarHeat.Line

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def triangleChamber (r : ℝ) (x y : V) (hp : 0 < r)
    (hx : ‖x‖ ^ 2 = 2 * r) (hy : ‖y‖ ^ 2 = 2 * r) (hxy : ⟪x, y⟫ = r) :
    Chamber (Submodule.span ℤ ({x,y} : Set V)) := by
  let A : Set V := {x,y}
  let L := Submodule.span ℤ A
  have hx' : x ∈ L := Submodule.subset_span (by simp [A])
  have hy' : y ∈ L := Submodule.subset_span (by simp [A])
  have hi : ∀ u ∈ A, ∀ v ∈ A, Multiple r ⟪u,v⟫ := by
    have e1 : Multiple r r := ⟨1,by simp⟩
    have e2 : Multiple r (2*r) := ⟨2,by simp⟩
    simp [A, real_inner_comm x y, hx, hy, hxy, e1, e2]
  let f : Fin (1+1) → V := ![x, (2 : ℝ) • y - x]
  have h1 : ‖f 1‖ ^ 2 = 6 * r := by
    change ‖(2 : ℝ) • y - x‖ ^ 2 = _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      mul_pow, real_inner_smul_left, real_inner_comm x y, hx, hy, hxy]
    ring
  have hf : Frame f := by
    constructor
    · intro i
      fin_cases i
      · exact hx.symm ▸ (show 0 < 2 * r by positivity)
      · exact h1.symm ▸ (show 0 < 6 * r by positivity)
    intro i j e
    fin_cases i <;> fin_cases j <;> first | exact (e rfl).elim |
      simp [f, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm x y, hx, hxy]
  have h0 : ‖f 0‖ ^ 2 = 2 * r := hx
  refine hf.simplex hp h0 (min_even hp (by simp [hx,hy]) hi) ?_ ?_ ?_ ?_ ?_
  · rw [Fin.sum_univ_two, h0, h1]
    field_simp
    linarith
  · apply space_support
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with e|e <;> rw [e]
    · exact space_mem f 0
    have hs := (space f).smul_mem (1/2 : ℝ)
      ((space f).add_mem (space_mem f 0) (space_mem f 1))
    change (1/2 : ℝ) • (x + ((2 : ℝ) • y - x)) ∈ _ at hs
    rwa [show (1/2 : ℝ) • (x + ((2 : ℝ) • y - x)) = y by module] at hs
  · exact ⟨Or.inr ⟨rfl,L.neg_mem hx'⟩, reflect_root (c := -1) (by norm_num) hp
      (by change -x = (-1 : ℝ) • x; simp) hx' hx hi⟩
  · let w : Mirror V := ⟨(2 : ℝ) • y - x,0⟩
    refine ⟨Or.inl rfl, preserved w ?_⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with e|e <;> rw [e]
    · rw [mirror_fixes (by
        change ⟪(2 : ℝ) • y - x,x⟫ = 0
        rw [inner_sub_left, real_inner_smul_left, real_inner_comm x y, real_inner_self_eq_norm_sq,
          hxy, hx, sub_self])]
      exact hx'
    apply reflect_coeff hy' (k := 1)
    · rw [one_smul]
      change (2 : ℝ) • y - x ∈ L
      rw [two_smul]; exact L.sub_mem (L.add_mem hy' hy') hx'
    · exact h1.symm ▸ (show 0 < 6 * r by positivity)
    · change 2 * ⟪(2 : ℝ) • y - x,y⟫ = 1 * ‖f 1‖ ^ 2
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hy, hxy, h1]
      ring
  · intro i
    fin_cases i
    refine ⟨Or.inl rfl, reflect_root (c := 2) two_ne_zero hp ?_ (L.sub_mem hx' hy') ?_ hi⟩
    · change x - ((2 : ℝ) • y - x) = (2 : ℝ) • (x - y)
      module
    rw [norm_sub_sq_real, hx, hy, hxy]
    ring
end
end PolarHeat
