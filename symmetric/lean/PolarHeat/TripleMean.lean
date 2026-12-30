/-
A weighted displacement sum orthogonal to the triangle determines the barycentric weights.
-/
import Mathlib.Tactic.Module
import PolarHeat.TripleIndependent

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L : Submodule ℤ V} {v w q : V}

theorem Triple.barycentric (h : Triple L q v w) {a b : ℝ} (hq : q = a • v + b • w)
    (A E F : ℝ) :
    let y := A • q + E • (q-v) + F • (q-w)
    (⟪y,v⟫ = 0 ∧ ⟪y,w⟫ = 0) ↔
      A = (1-a-b)*(A+E+F) ∧ E = a*(A+E+F) ∧ F = b*(A+E+F) := by
  intro y
  have he : y = (a*(A+E+F)-E) • v + (b*(A+E+F)-F) • w := by
    unfold y
    rw [hq]
    module
  constructor
  · rintro ⟨hv,hw⟩
    have h0 : y = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by
      conv_lhs => rhs; rw [he]
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hv,hw];ring)
    obtain ⟨h₁,h₂⟩ := h.unique _ _ (he.symm.trans h0)
    exact ⟨by linarith,by linarith,by linarith⟩
  rintro ⟨_,h₁,h₂⟩
  rw [he,← h₁,← h₂,sub_self,sub_self]
  simp
end
end PolarHeat
