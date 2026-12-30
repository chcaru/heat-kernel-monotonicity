/-
The full closed chamber criterion and Euclidean distances including all boundary ties.
-/
import PolarHeat.HighestMarks
import PolarHeat.WeylCoroots

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

lemma coroot_bound (ha : a ≠ 0) :
    2 * ⟪x,corootOf a⟫ ≤ ‖corootOf a‖ ^ 2 ↔ ⟪x,a⟫ ≤ 1 := by
  have hn := norm_pos_iff.mpr ha
  rw [corootOf,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by positivity),mul_pow]
  field_simp

/-- The closed affine chamber, also meaningful for products or a Euclidean summand. -/
def Closed (R : ι → Factor V) (q x : V) := Dominant R q x ∧ InCell (corootSpan R) x

variable [Fintype ι]

lemma cell (f : Arrangement R) :
    InCell (corootSpan R) x ↔ ∀ a ∈ roots R, ⟪x,a⟫ ≤ 1 := by
  rw [← both.span,(both.crystal (central f) f.inv).cell]
  constructor
  · rintro h a ha
    apply (coroot_bound (f.ne ha)).mp
    apply h
    obtain ⟨i,rfl|rfl⟩ := ha
    · exact ⟨i,Or.inl rfl⟩
    exact ⟨i,Or.inr (by simp [corootOf])⟩
  rintro h _ ⟨i,rfl|rfl⟩
  · exact (coroot_bound (f.nz i)).mpr (h _ ⟨i,Or.inl rfl⟩)
  rw [show -corootOf (R i).a = corootOf (-(R i).a) by simp [corootOf]]
  exact (coroot_bound (neg_ne_zero.mpr (f.nz i))).mpr (h _ ⟨i,Or.inr rfl⟩)

theorem height_test (f : Oriented R q) {θ : V} (h : Highest R q θ) :
    Closed R q x ↔ Dominant R q x ∧ ⟪x,θ⟫ ≤ 1 := by
  rw [Closed,cell f.toArrangement]
  refine and_congr_right fun d => ⟨fun k => k _ h.1.1,?_⟩
  intro he a ha
  rcases f.sign ha with hp|hp
  · have hl := d.nonneg (h.2 _ hp)
    rw [inner_sub_right] at hl
    linarith
  have hl := d _ hp
  rw [inner_neg_right] at hl
  linarith

theorem difference (f : Oriented R q) (hx : Closed R q x) (hy : Closed R q y) :
    InCell (corootSpan R) (x-y) := by
  apply (cell f.toArrangement).mpr
  intro a ha
  rw [inner_sub_left]
  rcases f.sign ha with h|h
  · exact (sub_le_self _ (hy.1 _ h)).trans ((cell f.toArrangement).mp hx.2 _ ha)
  have hu := hx.1 _ h
  have hl := (cell f.toArrangement).mp hy.2 _ h.1
  rw [inner_neg_right] at hu hl
  linarith

end Alcove

end
end PolarHeat.Harmonic
