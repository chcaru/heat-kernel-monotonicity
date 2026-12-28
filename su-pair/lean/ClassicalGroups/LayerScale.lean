/-
Quantities in the moving range for the edge profile.
-/
import ClassicalGroups.SeriesAtZero

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def gap (z : ℝ) := √(1-4/z)
def sigma (z : ℝ) := (1-gap z)/2
def rho (z : ℝ) := 1-sigma z
def rate (z : ℝ) := z * rho z

structure Scale (m : ℕ) (T z : ℝ) : Prop where
  rank : 0 < m
  left : 4 < z
  right : z ≤ 12
  eq : 2*T = m*z

namespace Scale
variable (w : Scale m T z)
include w

theorem pos : 0 < T := by
  have := w.rank
  have := w.left
  have hz : 0 < z := by linarith
  linarith [w.eq,show 0 < (m:ℝ)*z by positivity]

theorem win : CentralCheck.EdgeRange m T := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast w.rank
  constructor <;> nlinarith [w.left,w.eq]

theorem gap_sq : gap z^2 = 1-4/z := by
  have h : 0 < z := by linarith [w.left]
  exact sq_sqrt (sub_nonneg.mpr ((div_le_one h).mpr w.left.le))

theorem gap_pos : 0 < gap z := by
  have h : 0 < z := by linarith [w.left]
  exact sqrt_pos.mpr (sub_pos.mpr ((div_lt_one h).mpr w.left))

theorem gap_lt : gap z < 1 := by
  have h : 0 < z := by linarith [w.left]
  nlinarith [w.gap_sq,show 0 < 4/z by positivity]

theorem sigma_bounds : 0 < sigma z ∧ sigma z < 1/2 := by
  rw [sigma]
  constructor <;> linarith [w.gap_pos,w.gap_lt]

theorem rho_bounds : 1/2 < rho z ∧ rho z < 1 := by
  rw [rho]
  constructor <;> linarith [w.sigma_bounds.1,w.sigma_bounds.2]

theorem rho_pos : 0 < rho z := by linarith [w.rho_bounds.1]

theorem equation : sigma z * rho z = 1/z := by
  rw [rho,sigma]
  rw [show 1/z = (4/z)/4 by ring]
  linarith [w.gap_sq]

theorem price : (m:ℝ)/(2*T) = sigma z * rho z := by
  have h : 0 < z := by linarith [w.left]
  have := w.rank
  rw [w.eq,w.equation]
  field_simp

theorem rate_bounds : 0 < rate z ∧ rate z ≤ 12 := by
  have h : 0 < z := by linarith [w.left]
  exact ⟨mul_pos h w.rho_pos,(mul_le_of_le_one_right h.le w.rho_bounds.2.le).trans w.right⟩

end Scale
end
end HeatKernel.FirstFoot.Layer
