/-
Transfer the finite mixed term through the sum of all branches, including both equal active branches.
-/
import PolarHeat.BisectorSum

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

variable {J : ℝ → V → ℝ}

variable [Fintype τ] [FiniteDimensional ℝ V] [DiscreteTopology Q]
    (h : ∀ y, Nearest L (mid z) y ↔ y = 0 ∨ y = z)
    (hn : z ∉ Q) (p : SheetExpansion Q R weight (shift J)) (tr : Transversal L Q W)
include h hn p tr

set_option maxHeartbeats 600000 in
theorem retain (hd : Distant Q weight J)
    (hs : ∀ t, 0 < t → ContDiff ℝ 2 (J t) ∧ Function.Even (J t))
    (hr : Tendsto (fun t => second (J t) (mid z) v z / J t (mid z) + B/t)
      (𝓝[>] (0:ℝ)) (𝓝 r)) :
    let U := totalKernel (shift J) W
    Tendsto (fun t => second (U t) (mid z) v z / U t (mid z) + B/t) (𝓝[>] (0:ℝ)) (𝓝 r) := by
  have hl := (sheet h tr.sub hn p ((h 0).mpr (Or.inl rfl))).value
  simp only [shift,sub_zero] at hl
  obtain ⟨U,hu,hh,hv,hw⟩ := paired_sum h hn p tr hd
  refine ratio (exp_pos _).ne' hl hr hv (hw v) ?_ ?_
  · intro t ht
    obtain ⟨h₁,h₂⟩ := opposite (hs t ht).2 (hs t ht).1 z v z
    rw [hh t ht]
    exact congrArg (fun a => J t (mid z) + a + U t (mid z)) h₁
  intro t ht
  obtain ⟨h₁,h₂⟩ := opposite (hs t ht).2 (hs t ht).1 z v z
  have hc : ContDiff ℝ 2 (fun y => J t (y-z)) :=
    (hs _ ht).1.comp (contDiff_id.sub contDiff_const)
  rw [hh t ht,second_add ((hs _ ht).1.add hc) (hu _ ht),
    second_add (hs _ ht).1 hc,h₂]

end Bisector
end
end PolarHeat
