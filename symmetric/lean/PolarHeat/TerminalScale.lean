/-
Treat a short terminal axis in B or BC and a long terminal double in C.
-/
import PolarHeat.TerminalFamily

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Terminal
open Signed

variable (h : End R q a n v) (f : Frame R q)
include h f

theorem short (t : Tie R) (he : Bond (v 0) a 2) : Nonempty (Cartan R) := by
  have hv := (h.vertex 0 (by omega)).1.1
  obtain ⟨e₁,e₂⟩ := he.metric (f.ne hv) (f.ne h.first.1.1)
  refine result h f t e₂ (x := a) rfl ?_ (Or.inl rfl) ?_
  · intro i hi
    by_cases e : i = 0
    · subst i
      rw [real_inner_comm]
      simp [delta]
      linarith
    rw [h.orth _ (by omega) hi,delta,if_neg e,mul_zero]
  intro i hi
  by_cases e : 0 < n
  · exact h.reduced f e hi
  have hi' : i = 0 := by omega
  rw [hi']
  exact f.odd hv h.first.1.1 (Or.inl he.1)

theorem long (t : Tie R) (he : Bond a (v 0) 2) (hn : 0 < n) : Nonempty (Cartan R) := by
  have hv := (h.vertex 0 (by omega)).1.1
  obtain ⟨e₁,e₂⟩ := he.metric (f.ne h.first.1.1) (f.ne hv)
  let ρ := ‖v 0‖^2 / 2
  let x := (1/2:ℝ) • a
  have ht : ‖v 0‖^2 = 2*ρ := by unfold ρ;ring
  refine result h f t ht (x := x) ?_ ?_ (Or.inr ⟨by unfold x;module,
    f.odd h.first.1.1 hv (Or.inl he.1)⟩) (fun i => h.reduced f hn)
  · unfold x ρ
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num),e₂]
    ring
  intro i hi
  rw [real_inner_smul_left]
  by_cases e : i = 0
  · subst i
    simp [delta]
    linarith
  rw [h.orth _ (by omega) hi,delta,if_neg e,mul_zero,mul_zero]

end Terminal

end
end PolarHeat.Dynkin
