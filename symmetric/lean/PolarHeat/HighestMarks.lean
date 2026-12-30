/-
Integral positive marks and strict pairing of the highest root with a nonzero dominant vector.
-/
import PolarHeat.CoweightLattice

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

variable (f : Dynkin.Frame R q) {θ : V} (h : Highest R q θ)

/-- Marks of the highest root with respect to the chosen chamber. -/
def mark (i : Vertex R q) : ℕ := (coordinate f (positive h.1) i).choose

lemma mark_eq (i : Vertex R q) : (basis f).coord i θ = mark f h i :=
  (coordinate f (positive h.1) i).choose_spec

theorem mark_pos (i : Vertex R q) : 0 < mark f h i := by
  classical
  obtain ⟨n,hn⟩ := coordinate f (h.2 _ i.property.1) i
  have he : (basis f).coord i i.val = 1 := by
    rw [← basis_apply f i,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    simp
  rw [map_sub,he,mark_eq f h] at hn
  exact_mod_cast (show (0:ℝ) < mark f h i by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem marked : (∑ i : Vertex R q, mark f h i • i.val) = θ := by
  conv_rhs => rw [← (basis f).sum_repr θ]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ,← mark_eq f h,Module.Basis.coord_apply,basis_apply]

lemma dominant_iff : Dominant R q x ↔ ∀ i : Vertex R q, 0 ≤ ⟪x,i.val⟫ := by
  refine ⟨fun d i => d _ i.property.1,fun d a ha => ?_⟩
  exact Dynkin.generate (P := fun a => 0 ≤ ⟪x,a⟫) (fun b hb => d ⟨b,hb⟩)
    (fun _ _ hu hv => by rw [inner_add_right]; exact add_nonneg hu hv) ha

variable [FiniteDimensional ℝ V]

include f in
lemma detects (d : Dominant R q x) (hn : x ≠ 0) :
    ∃ i : Vertex R q, 0 < ⟪x,i.val⟫ := by
  by_contra! he
  apply hn
  rw [← dual_expansion f x]
  exact sum_eq_zero fun i _ => by rw [le_antisymm (he i) (dominant_iff.mp d i),zero_smul]

include f h in
lemma detects_highest (d : Dominant R q x) (hn : x ≠ 0) : 0 < ⟪x,θ⟫ := by
  obtain ⟨i,hi⟩ := detects f d hn
  exact hi.trans_le (sub_nonneg.mp (by rw [← inner_sub_right]; exact d.nonneg (h.2 _ i.property.1)))

end Alcove

end
end PolarHeat.Harmonic
