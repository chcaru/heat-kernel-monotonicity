/-
The length test eliminates the nonintegral C and D periods outside the low ranks.
-/
import PolarHeat.HalfPeriods

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


lemma Chart.signed_pair (h : Chart r f) (hz : Spin r f z) (hij : i ≠ j) :
    ∃ u ∈ even f, ⟪u,z⟫ = r ∧ ‖u‖^2 = 2*r := by
  obtain ⟨u,hu,hu',hu''⟩ := h.signed hz i
  obtain ⟨v,hv,hv',hv''⟩ := h.signed hz j
  have ho : ⟪u,v⟫ = 0 := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [h.hf.ortho _ _ hij]
  refine ⟨u+v,?_,by rw [inner_add_left,hu',hv'];ring,
    by rw [norm_add_sq_real,hu'',hv'',ho];ring⟩
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact sum_mem f i j
  · rw [← sub_eq_add_neg];exact diff_mem f i j
  · rw [add_comm,← sub_eq_add_neg];exact diff_mem f j i
  rw [← neg_add,Submodule.neg_mem_iff];exact sum_mem _ _ _

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

lemma Data.shortest (d : Data r s l m f R L) (hne : ¬ L ≤ cube f) :
    ∃ z, Outside L (L ⊓ cube f) z ∧ Spin r f z := by
  obtain ⟨z,hz⟩ := outside_exists (show L ⊓ cube f ≤ L from inf_le_left)
    (fun e => hne (e.trans inf_le_right))
  exact ⟨z,hz,d.spin d.lo d.hi hz⟩

lemma Data.no_half_C (d : Data r s l m f R L) (hn : 2 ≤ n)
    (hlo : cube f ≤ L) (c : CentralTests R L (cube f)) : L = cube f := by
  refine le_antisymm ?_ hlo
  by_contra he
  obtain ⟨z,hz,hs⟩ := d.shortest he
  obtain ⟨u,hu,hu',hu''⟩ := d.signed hs 0
  have hm : u ∈ cube f := by
    rcases hu with rfl|rfl
    · exact unit_mem f 0
    exact (cube f).neg_mem (unit_mem f 0)
  have hb := TypeA.central_half c (le_inf hlo le_rfl) hz hm (hu''.symm ▸ d.positive)
    (by rw [hu',hu''];ring)
  rw [hu'',d.spin_length hs] at hb
  have hr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [d.positive]

lemma Data.no_half_D (d : Data r s l m f R L) (hn : 4 ≤ n)
    (c : CentralTests R L (even f)) : L = even f ∨ L = cube f := by
  apply integral_options d.lo
  by_contra he
  obtain ⟨z,hz,hs⟩ := d.shortest he
  obtain ⟨u,hu,hu',hu''⟩ := d.signed_pair hs
    (show (0 : Fin (n+1)) ≠ ⟨1,by omega⟩ by simp)
  have hb := TypeA.central_half c (le_inf d.lo (even_le f)) hz hu
    (by rw [hu''];exact mul_pos two_pos d.positive) (by rw [hu',hu''])
  rw [hu'',d.spin_length hs] at hb
  have hr : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [d.positive]
end
end PolarHeat.ClassicalType
