/-
Choose the matrix tilt in the direction of the chord from 1 to g.
The square of its Hilbert-Schmidt length is twice the trace deficit.
This gives Gaussian decay with an explicit dimension-dependent cost.
-/
import MatrixHeat.Shifted

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Matrix

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem shift_gap (a : ℝ) (g : SU n) :
    shiftValue (a • (star g.val - 1)) g = a * gap g := by
  have hu : g.val ∈ unitary (Mat n) := (mem_specialUnitaryGroup_iff.mp g.property).1
  rw [shiftValue,proj,proj,smul_mul_assoc,sub_mul,hu.1,one_mul,mul_one,
    trace_smul,trace_smul,trace_sub,trace_sub,Complex.smul_re,Complex.smul_re,
    Complex.sub_re,Complex.sub_re,adjTrace,Matrix.trace_one,Complex.natCast_re,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul,gap]
  ring

theorem gaussian (hn : 0 < n) (ht : 0 < t) (g : SU n) :
    density (t+t) g ≤ density t (1 : SU n) *
      exp (frameCost n * t - gap g / (8 * frameCost n * t)) := by
  let a := (4 * frameCost n * t)⁻¹
  let A := a • (star g.val - 1)
  have hd := frameCost_pos n
  have he : growth A * t - shiftValue A g = frameCost n * t - gap g / (8 * frameCost n * t) := by
    unfold A
    rw [shift_gap,growth,speed_scale,speed_gap]
    unfold a
    field_simp
    ring
  rw [← he]
  exact shifted_bound hn ht A g

theorem gaussian_time (hn : 0 < n) (ht : 0 < t) (g : SU n) :
    density t g ≤ density (t/2) (1 : SU n) *
      exp (frameCost n * (t/2) - gap g / (4 * frameCost n * t)) := by
  have he := gaussian hn (half_pos ht) g
  rwa [add_halves,show 8 * frameCost n * (t/2) = 4 * frameCost n * t by ring] at he

end
end HeatKernel.FirstFoot.MatrixHeat
