/-
A least-energy word with sufficiently small total energy has only one step vector.
-/
import PolarHeat.ChainReplacement
import PolarHeat.ShortSummand
import PolarHeat.ShortEquality

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

variable {M} {D : Submodule ℝ T} {n j : ℕ} {x y : H} {e f r : ℝ}
namespace Chain

variable {X : Type} [MetricSpace X] {q : M.Orbit X} [FiniteDimensional ℝ T]

set_option maxHeartbeats 600000 in
theorem rigid (d : q.Normal) (s : M.Summand D) (h : M.Chain D n x e)
    (hs : 4 * e < d.r^2) (hm : ∀ g, M.Chain D n x g → e ≤ g) :
    ∃ a ∈ D, x = M.point ((n:ℝ) • a) ∧ e = n * ‖a‖^2 := by
  induction n generalizing x e with
  | zero =>
    rw [Chain] at h
    exact ⟨0,D.zero_mem,by simp [M.point_zero,h.1,h.2]⟩
  | succ n ih =>
    rw [Chain] at h
    obtain ⟨a,ha,y,f,hf,rfl,rfl⟩ := h
    have hl : ∀ g, M.Chain D n y g → f ≤ g :=
      fun g hg => le_of_add_le_add_left (hm _ (hg.prepend ha))
    obtain ⟨b,hb,rfl,rfl⟩ := ih hf (by linarith [sq_nonneg ‖a‖]) hl
    refine ⟨a,ha,?_⟩
    cases n with
    | zero => simp [point,M.travel_zero]
    | succ n =>
      have hi : ‖a‖ + ‖b‖ < d.r := by
        rw [Nat.cast_succ] at hs
        nlinarith [d.pos,sq_nonneg (‖a‖-‖b‖),sq_nonneg ‖b‖,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖b‖)]
      have ht := hm _ (alternate s ha hb (d.mix_mem s ha hb hi) (d.mixed hi).1 n)
      have eq : a = b := d.equal_steps hi (by rw [Nat.cast_succ] at ht; linarith)
      subst b
      rw [Nat.cast_succ (n+1),add_smul,one_smul,add_comm _ a,
        M.point_add (by rw [map_smul];exact (Commute.refl _).smul_right _ :
          Commute (M.P a) (M.P (((n+1:ℕ):ℝ) • a)))]
      exact ⟨rfl,by ring⟩

end Chain

end SymmetricPair
end
end PolarHeat
