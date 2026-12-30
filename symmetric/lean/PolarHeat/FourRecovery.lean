/-
Recover the four equal orthogonal axes by successive addition along the F4 diagram.
-/
import PolarHeat.FourEntry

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

variable {d : V}

set_option maxHeartbeats 600000 in
theorem construct (hp : 0 < ρ) (ha : ‖a‖^2 = 4*ρ) (hb : ‖b‖^2 = 4*ρ) (hc : ‖c‖^2 = 2*ρ)
    (hd : ‖d‖^2 = 2*ρ) (hab : ⟪a,b⟫ = -2*ρ) (hbc : ⟪b,c⟫ = -2*ρ)
    (hcd : ⟪c,d⟫ = -ρ) (hac : ⟪a,c⟫ = 0) (had : ⟪a,d⟫ = 0) (hbd : ⟪b,d⟫ = 0) :
    ∃ A B C D, SquareAxes ρ A B C D ∧
      a = A-B-C-D ∧ b = (2:ℝ) • D ∧ c = C-D ∧ d = B-C := by
  let D := (1/2:ℝ) • b
  let C := c+D
  let B := d+C
  let A := a+B+C+D
  have eD : ‖D‖^2 = ρ := by
    unfold D
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num),hb];ring
  have aD : ⟪a,D⟫ = -ρ := by rw [real_inner_smul_right,hab];ring
  have cD : ⟪c,D⟫ = -ρ := by rw [real_inner_smul_right,real_inner_comm b c,hbc];ring
  have dD : ⟪d,D⟫ = 0 := by rw [real_inner_smul_right,real_inner_comm b d,hbd,mul_zero]
  have eC : ‖C‖^2 = ρ := by rw [norm_add_sq_real,hc,eD,cD];ring
  have aC : ⟪a,C⟫ = -ρ := by rw [inner_add_right,hac,aD,zero_add]
  have dC : ⟪d,C⟫ = -ρ := by rw [inner_add_right,real_inner_comm c d,hcd,dD,add_zero]
  have CD : ⟪C,D⟫ = 0 := by rw [inner_add_left,cD,real_inner_self_eq_norm_sq,eD,neg_add_cancel]
  have eB : ‖B‖^2 = ρ := by rw [norm_add_sq_real,hd,eC,dC];ring
  have aB : ⟪a,B⟫ = -ρ := by rw [inner_add_right,had,aC,zero_add]
  have BC : ⟪B,C⟫ = 0 := by rw [inner_add_left,dC,real_inner_self_eq_norm_sq,eC,neg_add_cancel]
  have BD : ⟪B,D⟫ = 0 := by rw [inner_add_left,dD,CD,zero_add]
  refine ⟨A,B,C,D,⟨hp,?_,eB,eC,eD,?_,?_,?_,BC,BD,CD⟩,by unfold A;abel,
    by unfold D;module,by unfold C;abel,by unfold B;abel⟩
  · unfold A
    rw [norm_add_sq_real,norm_add_sq_real,norm_add_sq_real,inner_add_left,aB,aC,BC,
      inner_add_left,inner_add_left,aD,BD,CD,ha,eB,eC,eD];ring
  · unfold A
    rw [inner_add_left,inner_add_left,inner_add_left,aB,real_inner_self_eq_norm_sq,eB,
      real_inner_comm B C,BC,real_inner_comm B D,BD];ring
  · unfold A
    rw [inner_add_left,inner_add_left,inner_add_left,aC,BC,real_inner_self_eq_norm_sq,eC,
      real_inner_comm C D,CD];ring
  unfold A
  rw [inner_add_left,inner_add_left,inner_add_left,aD,BD,CD,real_inner_self_eq_norm_sq,eD];ring

end F4

end Grid

end
end PolarHeat.Dynkin
