/-
Connectedness of the simple-root diagram follows from connectedness of the whole root system.
-/
import PolarHeat.SimpleGeneration

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Frame
variable (f : Frame R q)
include f

open Submodule

theorem spread (D : Submodule ℝ V) (hD : ∀ a ∈ base R q, a ∈ D ∨ a ∈ Dᗮ) (hx : x ∈ roots R) :
    x ∈ D ∨ x ∈ Dᗮ := by
  refine f.orbit hD ?_ ?_ ?_ hx
  · intro a ha _
    exact (hD a ha).imp (D.smul_mem _) (Dᗮ.smul_mem _)
  · intro a ha
    exact ha.imp D.neg_mem Dᗮ.neg_mem
  intro a ha b _ hb
  rw [reflect_eq]
  rcases hD a ha with ha|ha <;> rcases hb with hb|hb
  · exact Or.inl (D.sub_mem hb (D.smul_mem _ ha))
  · rw [height_eq,(mem_orthogonal' D _).mp hb a ha,mul_zero,zero_div,zero_smul,sub_zero]
    exact Or.inr hb
  · rw [height_eq,ha _ hb,mul_zero,zero_div,zero_smul,sub_zero]
    exact Or.inl hb
  exact Or.inr (Dᗮ.sub_mem hb (Dᗮ.smul_mem _ ha))

theorem connected (P : V → Prop) (start : ∃ a ∈ base R q, P a)
    (cross : ∀ a ∈ base R q, P a → ∀ b ∈ base R q, ⟪a,b⟫ ≠ 0 → P b)
    (hb : b ∈ base R q) : P b := by
  let D := Submodule.span ℝ {v | v ∈ base R q ∧ P v}
  have ho (x) (hx : x ∈ base R q) (hp : ¬P x) : x ∈ Dᗮ := by
    suffices D ≤ (ℝ ∙ x)ᗮ by
      intro y hy
      rw [real_inner_comm]
      exact this hy _ (mem_span_singleton_self x)
    apply span_le.mpr
    rintro a ⟨ha,hp'⟩
    change a ∈ (ℝ ∙ x)ᗮ
    rw [mem_orthogonal_singleton_iff_inner_right,real_inner_comm]
    exact Classical.byContradiction fun hn => hp (cross a ha hp' x hx hn)
  have hs (i) : (R i).a ∈ D ∨ (R i).a ∈ Dᗮ := by
    apply f.spread D _ ⟨i,Or.inl rfl⟩
    intro a ha
    by_cases hp : P a
    · exact Or.inl (subset_span ⟨ha,hp⟩)
    exact Or.inr (ho _ ha hp)
  have same (i j) (e : Deck.linked R i j) : (R i).a ∈ D ↔ (R j).a ∈ D := by
    induction e with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    | rel i j hn =>
      constructor
      · exact fun hi => (hs j).resolve_right fun hj => hn (hj _ hi)
      exact fun hj => (hs i).resolve_right fun hi => hn ((mem_orthogonal' D _).mp hi _ hj)
  obtain ⟨a,ha,hp⟩ := start
  have haD : a ∈ D := subset_span ⟨ha,hp⟩
  obtain ⟨i,hi⟩ := ha.1.1
  have hiD : (R i).a ∈ D := by rcases hi with rfl|rfl <;> simpa using haD
  obtain ⟨j,hj⟩ := hb.1.1
  have hjD := (same i j (f.join i j)).mp hiD
  have hbD : b ∈ D := by rcases hj with rfl|rfl <;> simp [hjD]
  by_contra hn
  exact f.ne hb.1.1 (inner_self_eq_zero.mp (ho _ hb hn _ hbD))

end Frame

end
end PolarHeat.Dynkin
