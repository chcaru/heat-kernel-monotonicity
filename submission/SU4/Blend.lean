/-
Assemble the first derivative of the heat kernel and its two partials.
The identity with the differentiated heat series carries the actual
Haar normalization and physical time.
-/
import SU4.Uniform
import SU4.Taylor

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


def polyU (v s : ℝ) :=
  U 15 block15 s + U 20 block20 s * v^5 + U 32 block32 s * v^17 +
  U 36 block36 s * v^21 + U 39 block39 s * v^24 + U 48 block48 s * v^33

def polyV (v s : ℝ) :=
  V 15 block15 s + V 20 block20 s * v^5 + V 32 block32 s * v^17 +
  V 36 block36 s * v^21 + V 39 block39 s * v^24 + V 48 block48 s * v^33

def polyW (v s : ℝ) :=
  5 * U 20 block20 s + 17 * U 32 block32 s * v^12 + 21 * U 36 block36 s * v^16 +
  24 * U 39 block39 s * v^19 + 33 * U 48 block48 s * v^28

def Z (v s : ℝ) := polyU v s + remU v s
def Zs (v s : ℝ) := polyV v s + remV v s
def Zv (v s : ℝ) := polyW v s + remW v s

lemma poly_space (v s : ℝ) : HasDerivAt (polyU v) (polyV v s) s := by
  unfold polyU polyV
  repeat' apply HasDerivAt.add
  · exact row15.du s
  · exact (row20.du s).mul_const _
  · exact (row32.du s).mul_const _
  · exact (row36.du s).mul_const _
  · exact (row39.du s).mul_const _
  · exact (row48.du s).mul_const _

lemma poly_param (v s : ℝ) : HasDerivAt (fun x => polyU x s) (polyW v s * v^4) v := by
  have h := hasDerivAt_id' v
  have h₀ := hasDerivAt_const v (U 15 block15 s)
  have h₁ := h₀.add ((h.pow 5).const_mul (U 20 block20 s))
  have h₂ := h₁.add ((h.pow 17).const_mul (U 32 block32 s))
  have h₃ := h₂.add ((h.pow 21).const_mul (U 36 block36 s))
  have h₄ := h₃.add ((h.pow 24).const_mul (U 39 block39 s))
  have h₅ := h₄.add ((h.pow 33).const_mul (U 48 block48 s))
  exact h₅.congr_deriv (by norm_num [polyW]; ring)

variable {v t : ℝ}

theorem Z_space (hv : v ∈ zone) (s : ℝ) : HasDerivAt (Z v) (Zs v s) s :=
  (poly_space v s).add (rem_space hv s)

theorem Z_param (hv : v ∈ zone) (s : ℝ) :
    HasDerivAt (fun x => Z x s) (Zv v s * v^4) v := by
  rw [Zv,add_mul]
  exact (poly_param v s).add (rem_param hv s)

theorem Zs_joint : ContinuousOn (fun z : ℝ × ℝ => Zs z.1 z.2) (zone ×ˢ Set.univ) := by
  have h : Continuous (fun z : ℝ × ℝ => polyV z.1 z.2) := by
    have h15 : Continuous (V 15 block15) :=
      continuous_iff_continuousAt.mpr fun x => (row15.dv x).continuousAt
    have h20 : Continuous (V 20 block20) :=
      continuous_iff_continuousAt.mpr fun x => (row20.dv x).continuousAt
    have h32 : Continuous (V 32 block32) :=
      continuous_iff_continuousAt.mpr fun x => (row32.dv x).continuousAt
    have h36 : Continuous (V 36 block36) :=
      continuous_iff_continuousAt.mpr fun x => (row36.dv x).continuousAt
    have h39 : Continuous (V 39 block39) :=
      continuous_iff_continuousAt.mpr fun x => (row39.dv x).continuousAt
    have h48 : Continuous (V 48 block48) :=
      continuous_iff_continuousAt.mpr fun x => (row48.dv x).continuousAt
    unfold polyV
    fun_prop
  exact h.continuousOn.add rem_joint

theorem amp_unit (ht : 3/2 ≤ t) : amp t ∈ Set.Icc 0 1 :=
  ⟨(amp_pos t).le,amp_top ht⟩

theorem physical (ht : 3/2 ≤ t) (s : ℝ) :
    _root_.deriv (profile t) s = Z (amp t) s * amp t^15 := by
  have h (k : ℕ) : velocity t (k+3) s = rawBand (k+3) (amp t) s * amp t^15 := by
    rw [velocity,rawBand,sum_mul]
    exact sum_congr rfl fun d hd => d.raw_eq (by rw [(mem_shell _ _).mp hd]; omega) t s
  rw [series_diff ht s,collect,Z,add_mul,remU,← tsum_mul_right]
  exact congrArg (_ + ·) (tsum_congr h)

end
end HeatKernel.FirstFoot.Witness
