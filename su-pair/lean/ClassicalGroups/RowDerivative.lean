/-
Polynomial operations, formal derivatives, and translation at the left endpoint.
-/
import ClassicalGroups.EstimateSeries
import ClassicalGroups.GradientInstructions

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

variable {a : ℤ} {x : ℝ}

theorem at_times (x : ℝ) (a : ℤ) (p : Coeffs) :
    atReal x (times a p) = a * atReal x p := by
  induction p with
  | nil => simp [atReal,times]
  | cons b p ih => rw [times,atReal,atReal,ih,Int.cast_mul];ring

theorem at_plus (x : ℝ) (p q : Coeffs) :
    atReal x (plus p q) = atReal x p + atReal x q := by
  induction p generalizing q with
  | nil => simp [plus,atReal]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,atReal]
    | cons b q => rw [plus,atReal,atReal,atReal,ih,Int.cast_add];ring

theorem at_move (x : ℝ) (n : ℤ) (p : Coeffs) :
    atReal x (move n p) = atReal (n+x) p := by
  induction p with
  | nil => simp [move,atReal]
  | cons a p ih =>
    rw [move,at_plus,at_times,atReal,atReal,ih]
    ring

theorem slope_cons (b : ℤ) (p : Coeffs) : slope (b::p) = dFrom 1 p := rfl

theorem dFrom_eq (x : ℝ) (a : ℤ) (p : Coeffs) :
    atReal x (dFrom a p) = a*atReal x p + x*atReal x (slope p) := by
  induction p generalizing a with
  | nil => simp [slope,dFrom,atReal]
  | cons b p ih =>
    rw [dFrom,atReal,atReal,ih,slope_cons,ih]
    push_cast
    ring

theorem at_deriv (p : Coeffs) (x : ℝ) :
    HasDerivAt (fun t => atReal t p) (atReal x (slope p)) x := by
  induction p with
  | nil => simpa [slope,dFrom,atReal] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    simp only [atReal,slope_cons]
    rw [dFrom_eq,Int.cast_one]
    exact ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)

theorem at_applyD (x : ℝ) (a : ℤ) (p : Coeffs) :
    atReal x (applyD a p) = atReal x (slope p) + a * atReal x p := by
  rw [applyD,at_plus,at_times]
end
end HeatKernel.FirstFoot.CentralCheck
