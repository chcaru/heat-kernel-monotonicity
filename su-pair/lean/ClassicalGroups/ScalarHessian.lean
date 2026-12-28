/-
The full Laplace identity fixes the scalar Hessian of the heat density at each central element.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ClassicalGroups.ScalarPlane

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open Geometric

theorem scalar_first (b : Fin n) (j : ℤ) (ht : 0 < t) {X : Mat n} (hx : Tangent X) :
    fderiv ℝ (space (Fin.pos b) t (scalar b j)) 0 X = 0 := by
  obtain ⟨v,hv,_,he⟩ := diagonalize b j t hx
  have hh := line_zero (space_smooth (Fin.pos b) ht (scalar b j)) X
  have hd := line_zero (plane_smooth b j ht) v
  simp_rw [he] at hh
  exact (hh.unique hd).trans ((plane_sym b j _).first_zero (plane_smooth b j ht) b _ hv)

theorem scalar_second (hn : 2 ≤ n) (b : Fin n) (j : ℤ) (ht : 0 < t) :
    ∃ c : ℝ, ∀ X : Mat n, Tangent X →
    second (space (Fin.pos b) t (scalar b j)) 0 X X = c * pairing X X := by
  obtain ⟨d,h⟩ := (plane_sym b j _).scalar (plane_smooth b j ht) hn
  refine ⟨d/(2*π)^2,fun X hx => ?_⟩
  obtain ⟨v,hv,hp,he⟩ := diagonalize b j t hx
  rw [← second_line (space_smooth (Fin.pos b) ht _),hp]
  simp_rw [he]
  rw [second_line (plane_smooth b j ht),h v hv]
  field_simp

theorem scalar_hessian (hn : 2 ≤ n) (b : Fin n) (j : ℤ) (ht : 0 < t)
    {X : Mat n} (hx : Tangent X) :
    second (space (Fin.pos b) t (scalar b j)) 0 X X =
      deriv (fun r => density r (scalar b j)) t / ((n:ℝ)^2-1) * pairing X X := by
  obtain ⟨c,hc⟩ := scalar_second hn b j ht
  obtain ⟨B,h⟩ := MetricHeat.coordinates_exist (Fin.pos b)
  rw [time_trace (Fin.pos b) ht _ h.toFrame,hc X hx]
  simp only [fun i => hc _ (h.tangent i),h.gram,if_true,mul_one,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h1 : 1 ≤ n^2 := by nlinarith
  rw [Nat.cast_sub h1,Nat.cast_pow,Nat.cast_one,mul_div_cancel_left₀]
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith
theorem central_form (hn : 2 ≤ n) (b : Fin n) (j : ℤ) (ht : 0 < t)
    {X Y : Mat n} (hx : Tangent X) (hy : Tangent Y) :
    second (space (Fin.pos b) t (scalar b j)) 0 X Y =
      deriv (fun r => density r (scalar b j)) t / ((n:ℝ)^2-1) * pairing X Y := by
  have hz : Tangent (X+Y) := (MetricHeat.directions n).add_mem hx hy
  have he : second (space (Fin.pos b) t (scalar b j)) 0 Y X =
      second (space (Fin.pos b) t (scalar b j)) 0 X Y :=
    (space_smooth (Fin.pos b) ht _).contDiffAt.isSymmSndFDerivAt (by simp) |>.eq Y X
  have hp : pairing (X+Y) (X+Y) =
      pairing X X + pairing X Y + (pairing Y X + pairing Y Y) := by
    simp [pairing,add_mul,mul_add]
    ring
  have hh := scalar_hessian hn b j ht hz
  simp only [map_add,_root_.add_apply,he,hp,pairing_symm Y X,
    scalar_hessian hn b j ht hx,scalar_hessian hn b j ht hy] at hh
  linarith
end
end HeatKernel.FirstFoot.Transitions
