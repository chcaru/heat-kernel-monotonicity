/-
The nonzero central alcove vertices are precisely the mark-one coweights.
-/
import PolarHeat.ClosedAlcove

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

variable [Fintype ι]

variable [FiniteDimensional ℝ V] (f : Dynkin.Frame R q) {θ : V} (h : Highest R q θ)

lemma omega_dominant (i : Vertex R q) : Dominant R q (omega f i) := by
  classical
  apply dominant_iff.mpr
  intro j
  rw [omega_simple]
  split <;> norm_num

lemma omega_ne (i : Vertex R q) : omega f i ≠ 0 := by
  classical
  intro he
  simpa [he] using omega_simple f i i

lemma omega_closed (i : Vertex R q) : Closed R q (omega f i) ↔ mark f h i = 1 := by
  rw [height_test f.toOriented h,omega_pair,mark_eq f h,and_iff_right (omega_dominant f i)]
  have hp := mark_pos f h i
  exact_mod_cast (show mark f h i ≤ 1 ↔ mark f h i = 1 by omega)

/-- A central point in a nonzero coset is the fundamental coweight at a mark-one node. -/
theorem vertices_iff :
    x ∈ coweights R ∧ Closed R q x ∧ x ≠ 0 ↔
      ∃ i : Vertex R q, mark f h i = 1 ∧ x = omega f i := by
  classical
  constructor
  · rintro ⟨hx,hc,hn⟩
    obtain ⟨i,hi⟩ := detects f hc.1 hn
    obtain ⟨k,hk⟩ := pairing hx i.property.1.1
    have one : 1 ≤ ⟪x,i.val⟫ := by
      rw [hk] at hi ⊢
      exact_mod_cast (show 1 ≤ k from Int.add_one_le_of_lt (by exact_mod_cast hi))
    have hd : Dominant R q (x-omega f i) := by
      apply dominant_iff.mpr
      intro j
      rw [inner_sub_left,omega_simple]
      split
      · subst j; exact sub_nonneg.mpr one
      rw [sub_zero]; exact dominant_iff.mp hc.1 _
    have he : x = omega f i := by
      by_contra hne
      have hp := detects_highest f h hd (sub_ne_zero.mpr hne)
      rw [inner_sub_left,omega_pair,mark_eq f h] at hp
      have hm : (1:ℝ) ≤ mark f h i := by exact_mod_cast mark_pos f h i
      linarith [((height_test f.toOriented h).mp hc).2]
    exact ⟨i,(omega_closed f h i).mp (he ▸ hc),he⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨omega_mem f i,(omega_closed f h i).mpr hi,omega_ne f i⟩

end Alcove

end
end PolarHeat.Harmonic
