/-
Classification from shell balance on orthogonal factors. Dimension
induction uses the real span, so sublattices of lower rank need not
be transported to a new type.
-/
import PolarHeat.Component

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L S T : Submodule ℤ V}

lemma Split.trivial (L : Submodule ℤ V) : Split L L ⊥ :=
  ⟨by simp, by simp⟩

lemma Split.smaller [FiniteDimensional ℝ V] (h : Split L S T) (hn : S ≠ ⊥) :
    Module.finrank ℝ (Submodule.span ℝ (T : Set V)) <
    Module.finrank ℝ (Submodule.span ℝ (L : Set V)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono h.symm.le) fun he => hn ?_
  apply bot_unique
  intro x hx
  have H (y : V) (hy : y ∈ Submodule.span ℝ (T : Set V)) : ⟪x, y⟫ = 0 := by
    induction hy using Submodule.span_induction with
    | mem v hv => exact h.ortho x hx _ hv
    | zero => exact inner_zero_right _
    | add v w _ _ hv hw => rw [inner_add_right, hv, hw, add_zero]
    | smul k v _ hv => rw [real_inner_smul_right, hv, mul_zero]
  have hz : ⟪x, x⟫ = 0 := H x (he (Submodule.subset_span (h.le hx)))
  simpa using inner_self_eq_zero.mp hz

theorem Balanced.peel [FiniteDimensional ℝ V] [DiscreteTopology L]
    (B : Balanced L) (hne : L ≠ ⊥) :
    ∃ S T, Split L S T ∧ Block S ∧ S ≠ ⊥ := by
  obtain ⟨r, m⟩ := exists_minimum hne
  obtain ⟨S, hS, hn, hs, ho⟩ := B.component m
  let R := Submodule.span ℤ (Roots L r)
  have h : Split R S (orthPeriods R S) := by
    apply (split_iff hs).mpr
    apply Submodule.span_le.mpr
    intro v hv
    by_cases h : v ∈ S
    · exact (le_sup_left : S ≤ S ⊔ orthPeriods R S) h
    · exact (le_sup_right : orthPeriods R S ≤ S ⊔ orthPeriods R S)
        ⟨Submodule.subset_span hv, ho v hv h⟩
  exact ⟨S, _, (m.split B.triangle).trans h, hS, hn⟩

/-- After restoring all scales, only the three claimed factors can occur. -/
theorem flat_of_balanced_factors [FiniteDimensional ℝ V] [DiscreteTopology L]
    (B : ∀ ⦃S T⦄, Split L S T → Balanced S) : FlatList L := by
  generalize he : Module.finrank ℝ (Submodule.span ℝ (L : Set V)) = d
  induction d using Nat.strong_induction_on generalizing L with
  | h d ih =>
    by_cases ht : L = ⊥
    · exact ht.symm ▸ FlatList.empty
    obtain ⟨S, T, g, hb, hn⟩ := (B (Split.trivial L)).peel ht
    have hd := g.smaller hn
    rw [he] at hd
    haveI : DiscreteTopology T := discrete_subperiod g.symm.le
    exact .cons g hb (ih _ hd (fun _ _ h => B (g.symm.trans h)) rfl)
end
end PolarHeat
