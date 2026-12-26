/-
Sums of the velocity increments and residuals over a centered interior block.
-/
import FirstFoot.BlockBoundary

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

structure InnerBlock (n i j : ℕ) : Prop where
  pos : 1 ≤ i
  order : i < j
  center : i+j+1 = n

def multiplicity (i j : ℕ) : ℝ := if j = i+1 then 3 else 2

def skewGap (i j : ℕ) (X : ℤ → ℝ) := spacing X i-spacing X j

namespace Motion

variable {n i j : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ}

def impulse (i j : ℕ) (T : ℝ) := ∑ k ∈ Ico i j, m.u T k

theorem impulse_zero (i j : ℕ) : m.impulse i j 0 = 0 := by
  simp [impulse,m.u_zero]

theorem impulse_deriv (i j : ℕ) (ht : 0 < T) :
    HasDerivAt (m.impulse i j) (∑ k ∈ Ico i j,m.F T k) T :=
  HasDerivAt.fun_sum (u := Ico i j) (A := fun i t => m.u t i)
    (A' := fun i => m.F T i) fun i _ => m.du i T ht

theorem impulse_cont (i j : ℕ) : ContinuousOn (m.impulse i j) (Set.Ici 0) :=
  continuousOn_finsetSum (Ico i j) fun k _ => m.u_cont k

theorem impulse_nonneg (hc : i+j+1 = n) (ht : 0 < T) :
    0 ≤ m.impulse i j T := by
  by_cases hij : i < j
  · have hf (t) (hu : 0 < t) := (m.field t hu).block forceInteraction (m.row t hu)
      hij.le (by omega) ((m.ordered t hu).upper i j hc hij)
    simpa only [one_mul,impulse] using m.velocity_sum ht (Ico i j) 1 hf
  · simp [impulse,Ico_eq_empty_of_le (le_of_not_gt hij)]

theorem impulse_residual (hc : i+j+1 = n) (ht : 0 < T) {g : ℤ → ℝ}
    (hg : Field signedBose (m.X T) (correction g)) :
    m.impulse i j T/2 ≤ ∑ k ∈ Ico i j, m.residual T g k := by
  by_cases hij : i < j
  · have hh := hg.block boseInteraction (m.row T ht)
      hij.le (by omega) ((m.ordered T ht).upper i j hc hij)
    rw [one_mul] at hh
    simp only [residual, impulse, sum_add_distrib, div_eq_mul_inv, ← sum_mul]
    exact le_add_of_nonneg_right (mul_nonneg hh (by positivity))
  · simp [impulse,Ico_eq_empty_of_le (le_of_not_gt hij)]

variable (hb : InnerBlock n i j)
include hb

theorem skew_nonneg (ht : 0 < T) : 0 ≤ skewGap i j (m.X T) := by
  obtain ⟨_,ho,hc⟩ := hb
  exact sub_nonneg.mpr (((m.ordered T ht).upper i j hc ho).edges ho (by omega))

theorem impulse_accel (ht : 0 < T) :
    force (spacing (m.X T) j)-force (spacing (m.X T) j+skewGap i j (m.X T)) ≤
    ∑ k ∈ Ico i j,m.F T k := by
  obtain ⟨hp,ho,hc⟩ := hb
  rw [skewGap,add_sub_cancel]
  exact (m.field T ht).boundary forceInteraction (m.row T ht)
    ho (by omega) ((m.ordered T ht).upper i j hc ho)

end Motion

end
end HeatKernel.FirstFoot
