/-
The positive eigenvalues agree along the nonorthogonality graph, hence on every irreducible block.
-/
import PolarHeat.RootCurvature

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

def kappa (R : ι → Factor V) (i : ι) : ℝ :=
  ⟪curvature R (R i).a,(R i).a⟫ / ‖(R i).a‖^2

theorem eigen (i : ι) :
    0 < kappa R i ∧ curvature R (R i).a = kappa R i • (R i).a := by
  obtain ⟨r,hr,he⟩ := root p w i
  have hk : kappa R i = r := by
    rw [kappa,he,real_inner_smul_left,real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (p.pos_sq i).ne']
  exact hk.symm ▸ ⟨hr,he⟩

theorem equal (h : linked R i j) : kappa R i = kappa R j := by
  induction h with
  | rel i j hij =>
    have h := symmetric R (R i).a (R j).a
    rw [(eigen p w i).2,(eigen p w j).2,real_inner_smul_left,
      real_inner_smul_left,real_inner_comm (R i).a (R j).a] at h
    exact mul_right_cancel₀ hij h
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h g => exact h.trans g

end Curved
end
end PolarHeat.Deck
