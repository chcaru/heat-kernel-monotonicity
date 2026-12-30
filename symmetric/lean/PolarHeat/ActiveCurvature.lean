/-
All components meeting a normal period nontrivially have the same scalar, including the flat component.
-/
import PolarHeat.BlockCurvature

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

namespace Curved

variable (p : Periods R L Q) (w : Weyl R)
include p w

omit p w in
lemma active {r s : ℝ} (hz : curvature R z = r • z) (A : Submodule ℝ V)
    (hs : ∀ x ∈ A, curvature R x = s • x) (ha : z ∉ Aᗮ) : s = r := by
  by_contra h
  apply ha
  intro x hx
  have he := symmetric R x z
  rw [hs x hx,hz,real_inner_smul_left,real_inner_smul_left,real_inner_comm x z] at he
  exact by_contra fun hn => h (mul_right_cancel₀ hn he)

lemma common (hz : Normal R z) :
    ∃ r : ℝ, 0 ≤ r ∧ curvature R z = r • z ∧
      (∀ i, z ∉ (block R i)ᗮ → kappa R i = r) ∧
      (z ∉ ((curved R)ᗮ)ᗮ → 0 = r) := by
  have hr : ∃ r : ℝ, 0 ≤ r ∧ curvature R z = r • z := by
    by_cases he : z = 0
    · exact ⟨0,le_rfl,by simp [he,curvature]⟩
    obtain ⟨r,hr⟩ := hz.parallel he
    refine ⟨r,?_,hr⟩
    have hh : 0 ≤ ⟪curvature R z,z⟫ := by
      rw [covariance]
      exact sum_nonneg fun i _ => mul_nonneg (p.pos i).le (mul_self_nonneg _)
    rw [hr,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
    exact nonneg_of_mul_nonneg_left hh (pow_pos (norm_pos_iff.mpr he) _)
  obtain ⟨r,hr,he⟩ := hr
  exact ⟨r,hr,he,fun i => active he _ (fun _ hx => scalar p w hx),
    active he _ (fun _ hx => by rw [zero hx,zero_smul])⟩

end Curved
end
end PolarHeat.Deck
