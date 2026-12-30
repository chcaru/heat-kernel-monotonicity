/-
Broken geodesics as words of transvections, with an additive energy.
-/
import PolarHeat.MatrixTravel

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

/-- Endpoint and energy of a word of a prescribed length in a tangent summand. -/
def Chain (D : Submodule ℝ T) : ℕ → H → ℝ → Prop
  | 0, x, e => x = M.o ∧ e = 0
  | n+1, x, e => ∃ a ∈ D, ∃ y f, Chain D n y f ∧ x = M.travel a y ∧ e = ‖a‖^2 + f

variable {M} {D : Submodule ℝ T} {n j : ℕ} {x y : H} {e f r : ℝ}
namespace Chain

theorem empty : M.Chain D 0 M.o 0 := by simp [Chain]

theorem prepend (h : M.Chain D n x e) (hv : v ∈ D) :
    M.Chain D (n+1) (M.travel v x) (‖v‖^2 + e) := by
  rw [Chain]
  exact ⟨v,hv,x,e,h,rfl,rfl⟩

theorem nonneg (h : M.Chain D n x e) : 0 ≤ e := by
  induction n generalizing x e with
  | zero => rw [Chain] at h; exact h.2.ge
  | succ n ih =>
    rw [Chain] at h
    obtain ⟨a,-,y,f,hf,-,rfl⟩ := h
    exact add_nonneg (sq_nonneg _) (ih hf)

theorem repeat_step (h : M.Chain D n x e) (hv : v ∈ D) (m : ℕ) :
    M.Chain D (n+m) (M.travel ((m:ℝ) • v) x) (m * ‖v‖^2 + e) := by
  induction m with
  | zero => simpa [M.travel_zero] using h
  | succ m ih =>
    have hi := ih.prepend hv
    have hc : Commute (M.P v) (M.P ((m:ℝ) • v)) := by
      rw [map_smul]
      exact (Commute.refl _).smul_right _
    rw [← mul_apply_eq_comp,← M.travel_add hc] at hi
    rw [Nat.cast_succ,add_smul,one_smul,add_comm _ v,add_mul,one_mul,
      add_comm (_ * _),add_assoc]
    exact hi

theorem straight (hv : v ∈ D) (m : ℕ) :
    M.Chain D m (M.point ((m:ℝ) • v)) (m * ‖v‖^2) := by
  simpa [point] using (empty (M := M)).repeat_step hv m

end Chain

end SymmetricPair
end
end PolarHeat
