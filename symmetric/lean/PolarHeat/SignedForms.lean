/-
Exhaustive list of central lattices in signed coordinates, with either half-spin form put in the same coordinates.
-/
import PolarHeat.RowsSignedAction
import PolarHeat.SignedLattices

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

open Harmonic

lemma Family.exchange (h : Family r s l m f R) :
    ∃ b : Fin (n+1) → V, Family r s l m b R ∧ cube b = cube f ∧
      extension b = even f ⊔ Submodule.span ℤ {halfSum f - f 0} := by
  obtain ⟨T,ht,hi,_,hc,he⟩ := h.toChart.exchange
  refine ⟨T ∘ f,h.reframe (p := Equiv.refl _) (h.transform T) ?_,hc,he⟩
  intro i
  by_cases e : i = 0 <;> simp [e,hi,ht]

theorem Family.forms (h : Family r s l m f R) (p : CentralForm R L) :
    L = cube f ∨ l = 0 ∧ L = even f ∨ s = 0 ∧ L = half f ∨
      s = 0 ∧ l = 0 ∧ Even (n+1) ∧
      (L = extension f ∨ L = even f ⊔ Submodule.span ℤ {halfSum f - f 0}) ∧
      ∃ b : Fin (n+1) → V, Family r 0 0 m b R ∧ L = extension b := by
  have a := h.model p
  by_cases hc : L ≤ cube f
  · rcases integral_options a.lo hc with he|he
    · right;left
      refine ⟨le_antisymm (le_of_not_gt ?_) h.long,he⟩
      intro hl
      exact h.unit_out 0 (he ▸ a.doubled hl (unit_mem f 0))
    exact .inl he
  have hs := le_antisymm (le_of_not_gt (mt a.single hc)) h.short
  subst s
  right;right
  by_cases he : cube f ≤ L
  · exact .inl ⟨rfl,half_eq he a.hi hc⟩
  have hl := le_antisymm (le_of_not_gt (mt a.doubled he)) h.long
  subst l
  have hc' := period_cases a.lo a.hi
  rcases hc' with h₁|h₁|h₁|h₁|h₁
  · exact (hc (h₁.trans_le (even_le _))).elim
  · exact (hc h₁.le).elim
  · exact .inl ⟨rfl,h₁⟩
  · change L = extension f at h₁
    exact .inr ⟨rfl,rfl,h.proper_even (fun u => he (u.trans h₁.ge)),.inl h₁,f,h,h₁⟩
  obtain ⟨b,hb,hb',hb''⟩ := h.exchange
  exact .inr ⟨rfl,rfl,hb.proper_even (by rw [hb',hb'',← h₁];exact he),.inr h₁,b,hb,
    h₁.trans hb''.symm⟩

end
end PolarHeat.ClassicalType
