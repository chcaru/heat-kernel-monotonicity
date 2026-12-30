/-
A complex regular point has a bounded everywhere defined inverse for the shifted equation.
-/
import PolarHeat.DiagonalClosure

open Filter Finset
open scoped Topology InnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Submodule ℂ H} {S : ℝ → Submodule ℂ H}
    {x y u v : H} {s t : ℝ} {z : ℂ}

/-- The shifted equation has a unique solution for every input in J, with a
uniform bound on the inverse. The graph uses the order (argument, value). -/
def RegularPoint (J : Submodule ℂ H) (G : Set (H × H)) (z : ℂ) : Prop :=
  (∀ y ∈ J, ∃! x, (x,y + z • x) ∈ G) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x y, (x,y + z • x) ∈ G → ‖x‖ ≤ C * ‖y‖

namespace Diagonal
variable (d : Diagonal J S)
include d

omit d in
lemma scalar (h : (x,z • x) ∈ MatrixGraph J S)
    (he : z ≠ t) (hu : u ∈ S t) : ⟪u,x⟫_ℂ = 0 := by
  have ha : ⟪u,z • x⟫_ℂ = (t:ℂ) * ⟪u,x⟫_ℂ := h.2.2 _ _ hu
  rw [inner_smul_right] at ha
  exact by_contra fun hn => he (mul_right_cancel₀ hn ha)

theorem eigen (t : ℝ) (x : H) :
    (x,(t:ℂ) • x) ∈ MatrixGraph J S ↔ x ∈ S t := by
  refine ⟨fun h => ?_,d.pair_mem⟩
  have he : x = d.part x t := by
    apply d.ext h.1 (d.sub t (d.part_mem x t))
    intro s u hu
    by_cases hh : s = t
    · subst s
      exact (d.part_inner x hu).symm
    rw [scalar h (fun e => hh (Complex.ofReal_injective e.symm)) hu,
      d.orthogonal hu (d.part_mem x t) hh]
  exact he.symm ▸ d.part_mem x t

theorem failure (hx : x ∈ S t) (hn : x ≠ 0) :
    ¬ RegularPoint J (MatrixGraph J S) (t:ℂ) := by
  intro hr
  obtain ⟨C,_,h⟩ := hr.2
  have he := h x 0 (by rw [zero_add];exact d.pair_mem hx)
  rw [norm_zero,mul_zero] at he
  exact hn (norm_le_zero_iff.mp he)

end Diagonal

end
end PolarHeat.Harmonic
