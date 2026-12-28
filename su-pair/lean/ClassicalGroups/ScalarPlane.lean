/-
The diagonal restriction of the full heat kernel is symmetric at a scalar, and detects all exponential directions.
-/
import ClassicalGroups.HeatCoordinates

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open Geometric MatrixHeat

theorem field_conj (hn : 0 < n) (t : ℝ) {M N : Mat n} (U : unitary (Mat n))
    (h : M * (U : Mat n) = (U : Mat n) * N) :
    field hn t M = field hn t N := by
  unfold MatrixHeat.field MatrixHeat.kernel
  refine congrArg (fun z : ℂ => z / n.factorial) (sum_congr rfl fun i _ => ?_)
  unfold part
  exact tsum_congr (fun m => by rw [term,term,chi_conjugate hn m.val M N U h])

def plane (b : Fin n) (j : ℤ) (t : ℝ) (x : Vec n) :=
  (field (Fin.pos b) t (root n j • point x)).re

theorem plane_sym (b : Fin n) (j : ℤ) (t : ℝ) : Sym (plane b j t) := by
  intro x p
  unfold plane
  apply congrArg Complex.re
  apply field_conj _ t ⟨p.permMatrix ℂ,perm_unitary p⟩
  change _ * p.permMatrix ℂ = p.permMatrix ℂ * _
  rw [smul_mul_assoc,mul_smul_comm,point_perm]

theorem plane_smooth (b : Fin n) (j : ℤ) (ht : 0 < t) : ContDiff ℝ 2 (plane b j t) := by
  have ha : ContDiff ℝ 2 (fun x : Vec n => root n j • point x) :=
    (contDiff_const (c := root n j)).smul (Geometric.point_smooth (n := n))
  exact Complex.reCLM.contDiff.comp ((extend (Fin.pos b) ht).smooth.comp ha)

theorem diagonalize (b : Fin n) (j : ℤ) (t : ℝ) {X : Mat n} (hx : Tangent X) :
    ∃ v : Vec n, (∑ i, v i) = 0 ∧ pairing X X = (2*π)^2 * ∑ i, (v i)^2 ∧
      ∀ r : ℝ, space (Fin.pos b) t (scalar b j) (r • X) = plane b j t (r • v) := by
  obtain ⟨v,U,he⟩ := decompose hx.1
  subst X
  have hv := hx.2
  rw [trace_conj,traceless] at hv
  refine ⟨v,hv,(cost_conj U (generator v)).trans (square_cost v),fun r => ?_⟩
  rw [space,scalar_eq,smul_mul_assoc,one_mul,← smul_mul_assoc,← mul_smul_comm,
    ← generator_smul,Turns.exp_conj,plane]
  apply congrArg Complex.re
  apply field_conj _ t U
  rw [smul_mul_assoc,mul_smul_comm,mul_assoc,Unitary.coe_star_mul_self,mul_one]
end
end HeatKernel.FirstFoot.Transitions
