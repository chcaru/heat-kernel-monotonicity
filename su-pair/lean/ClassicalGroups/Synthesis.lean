/-
Entire quotients of alternants. The finite determinant identity is passed
to a limit through the entries. No rearrangement of a conditionally
convergent sum over tuples is needed.
-/
import ClassicalGroups.Entire
import ClassicalGroups.Binet
import ClassicalGroups.Interpolation
import ClassicalGroups.TimeSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ}

def synth (A : ℕ → Fin r → ℝ) (x : Coord r) :=
  (Matrix.of fun j i => divided (fun k => A k i) x j).det

def synthTerm (A : ℕ → Fin r → ℝ) (K : Fin r → ℕ) (x : Coord r) :=
  schur K x * (Matrix.of (A ∘ K)).det

def decay (A : ℕ → Fin r → ℝ) := ∀ i, Rapid fun k => A k i

variable {A : ℕ → Fin r → ℝ}

theorem decay.analytic (ha : decay A) (x : Coord r) : AnalyticAt ℝ (synth A) x := by
  unfold synth
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def,zsmul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => (ha i).analytic (σ i) x)

theorem decay.continuous (ha : decay A) : Continuous (synth A) :=
  continuous_iff_continuousAt.mpr fun x => (ha.analytic x).continuousAt

theorem decay.limit (ha : decay A) (x : Coord r) :
    Tendsto (fun m => ∑ K ∈ tuples r (range m), synthTerm A K x) atTop
      (𝓝 ((r.factorial : ℝ) * synth A x)) := by
  simp only [synthTerm,schur,binet (basis x) A]
  apply Tendsto.const_mul
  apply Family.det_limit
  exact fun i j => ((ha j).divided_sum x i).hasSum.tendsto_sum_nat

theorem decay.symmetric (ha : decay A) (x : Coord r) (σ : Equiv.Perm (Fin r)) :
    synth A (x ∘ σ) = synth A x := by
  apply mul_left_cancel₀ (by positivity : (r.factorial:ℝ) ≠ 0)
  apply tendsto_nhds_unique_of_eventuallyEq (ha.limit (x ∘ σ)) (ha.limit x)
  exact Eventually.of_forall fun m => sum_congr rfl fun K _ => by simp only [synthTerm,schur_perm]

def powerSeries (a : ℕ → ℝ) (z : ℝ) := ∑' k, z^k * a k

theorem Rapid.interpolate {a : ℕ → ℝ} (ha : Rapid a) (x : Coord r) (j : Fin r) :
    ∑ i, divided a x i * nodes x i j = powerSeries a (x j) := by
  have hh (i : Fin r) : Summable fun k => basis x k i * a k * nodes x i j :=
    (ha.divided_sum x i).mul_right _
  simp only [divided,← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun i _ => hh i)]
  apply tsum_congr
  intro k
  rw [← ClassicalGroups.interpolate x k j,Finset.sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem decay.alternant (ha : decay A) (x : Coord r) :
    delta x * synth A x =
    (Matrix.of fun i j => powerSeries (fun k => A k i) (x j)).det := by
  rw [mul_comm,synth,← Matrix.det_transpose,← det_nodes,← Matrix.det_mul]
  congr 1
  ext i j
  exact (ha i).interpolate x j
end
end HeatKernel.ClassicalGroups
