/-
Convert orthogonal axes to the integral metric used by the F4 checks.
-/
import PolarHeat.FourCoordinatesSum

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

namespace F4
variable {A A' C D' : V}

structure SquareAxes (ρ : ℝ) (A B C D : V) : Prop where
  pos : 0 < ρ
  a : ‖A‖^2 = ρ
  b : ‖B‖^2 = ρ
  c : ‖C‖^2 = ρ
  d : ‖D‖^2 = ρ
  ab : ⟪A,B⟫ = 0
  ac : ⟪A,C⟫ = 0
  ad : ⟪A,D⟫ = 0
  bc : ⟪B,C⟫ = 0
  bd : ⟪B,D⟫ = 0
  cd : ⟪C,D⟫ = 0

namespace SquareAxes
variable (h : SquareAxes ρ A A' C D')
include h

theorem size (i : Fin 4) : ‖![A,A',C,D'] i‖^2 = ρ := by
  fin_cases i
  · exact h.a
  · exact h.b
  · exact h.c
  exact h.d

theorem basis : Basis ρ metric ![A,A',C,D'] := by
  refine ⟨h.pos,?_,?_,?_⟩
  · intro i
    rw [h.size]
    fin_cases i <;> simp [metric]
  · intro i j he
    have ba := (real_inner_comm A A').trans h.ab
    have ca := (real_inner_comm A C).trans h.ac
    have da := (real_inner_comm A D').trans h.ad
    have cb := (real_inner_comm A' C).trans h.bc
    have db := (real_inner_comm A' D').trans h.bd
    have dc := (real_inner_comm C D').trans h.cd
    fin_cases i <;> fin_cases j <;> first | exact (he rfl).elim | exact h.ab | exact h.ac | exact h.ad | exact h.bc | exact h.bd | exact h.cd | exact ba | exact ca | exact da | exact cb | exact db | exact dc
  intro i he
  have e := h.size i
  rw [he,norm_zero,zero_pow (by decide)] at e
  exact h.pos.ne e

end SquareAxes

end F4

end Grid

end
end PolarHeat.Dynkin
