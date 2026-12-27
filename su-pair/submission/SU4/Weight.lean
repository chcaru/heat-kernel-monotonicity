/-
The three successive drops of a highest weight. Its squared norm after
centering gives the Casimir exponent in quarters. Branching also works
when the input angles coincide.
-/
import SU4.Branch

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

structure Label where
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq, Repr

namespace Label
def A (d : Label) := d.a + d.b + d.c + 3
def B (d : Label) := d.b + d.c + 2
def C (d : Label) := d.c + 1
def L (d : Label) := d.a + d.b + d.c
def m (d : Label) : Fin 4 → ℤ := ![↑d.A, ↑d.B, ↑d.C, 0]
def P (d : Label) : ℕ :=
  3*d.a^2 + 4*d.b^2 + 3*d.c^2 + 4*d.a*d.b + 2*d.a*d.c + 4*d.b*d.c +
  12*d.a + 16*d.b + 12*d.c

def D (d : Label) : ℝ :=
  ((d.a:ℝ)+1)*(d.b+1)*(d.c+1)*(d.a+d.b+2)*(d.b+d.c+2)*(d.a+d.b+d.c+3)/12

variable (d : Label)
theorem ab : d.B < d.A := by unfold A B; omega
theorem bc : d.C < d.B := by unfold B C; omega
theorem cp : 0 < d.C := Nat.succ_pos _

theorem strict : StrictAnti d.m := by
  refine Fin.strictAnti_iff_succ_lt.mpr ?_
  intro i
  fin_cases i
  · change (d.B:ℤ) < d.A
    exact_mod_cast d.ab
  · change (d.C:ℤ) < d.B
    exact_mod_cast d.bc
  · change (0:ℤ) < d.C
    exact_mod_cast d.cp

theorem energy : casimir d.m = d.P / (4:ℝ) := by
  simp [casimir,squares,P,m,A,B,C,Fin.sum_univ_succ,rhoSq]
  ring

theorem size : dimension d.m = (d.D:ℂ) := by
  have zero : Ioi (0:Fin 4) = {1,2,3} := by decide
  simp [dimension,vandermonde_product,Weyl.factorials,Fin.prod_univ_succ,
    zero,m,A,B,C,D,Nat.factorial]
  ring

theorem pos : 0 < d.D := by unfold D; positivity

theorem gap : 2*d.L*(d.L+6) ≤ d.P := by
  have hh : 0 ≤ ((d.a:ℤ)-d.c)^2 + 2*(d.b:ℤ)^2 + 4*d.b := by positivity
  unfold L P
  zify
  nlinarith

theorem alt (u : Vec 4) :
    alternant d.m u = four d.A d.B d.C (zeta (u 0)) (zeta (u 1)) (zeta (u 2)) (zeta (u 3)) := by
  rw [← four_ordinary,alternant]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply,← oscillation_zpow]
  fin_cases i <;> fin_cases j <;> simp [m]

theorem principal (u : Vec 4) :
    Weyl.delta u = delta4 (zeta (u 0)) (zeta (u 1)) (zeta (u 2)) (zeta (u 3)) := by
  have he : staircase 4 = m ⟨0,0,0⟩ := by funext i; fin_cases i <;> rfl
  rw [Weyl.delta,he,alt]
  change four 3 2 1 _ _ _ _ = _
  simp only [four,three,det3,delta4]
  ring

theorem expand {u : Vec 4} (hu : ∑ i, u i = 0) :
    character u d.m = schur d.A d.B d.C (zeta (u 0)) (zeta (u 1)) (zeta (u 2)) (zeta (u 3)) := by
  refine clear_extension (by decide) hu (f := fun v =>
    schur d.A d.B d.C (zeta (v 0)) (zeta (v 1)) (zeta (v 2)) (zeta (v 3))) ?_ ?_
  · unfold schur basis4 basis3 basis2
    refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ?_
    unfold zeta Weyl.oscillation
    fun_prop
  intro v _
  rw [alt,principal,identity d.ab d.bc]

end Label

end
end HeatKernel.FirstFoot.Witness
