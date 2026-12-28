/-
First-edge rays in the same coordinates as the group kernel, including the foot and the center.
-/
import ClassicalGroups.EdgeProfile

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

open Turns Transitions Branches
open scoped Matrix.Norms.L2Operator

variable {i : Fin (m+1)} {t s : ℝ}
def basePoint (m : ℕ) (D : ℝ) := (-D) • Branches.column (0:Fin (m+1))
def direction (i : Fin (m+1)) (D : ℝ) := basePoint m D - Branches.column i
def angles (i : Fin (m+1)) (D : ℝ) := Transitions.lift i 1 + D • Transitions.lift 0 1

theorem zero_mean (i : Fin (m+1)) (D : ℝ) : ∑ j, angles i D j = 0 := by
  simp [angles,sum_add_distrib,← mul_sum,lift_sum]

theorem span (hi : i ≠ 0) (hd : D ∈ Set.Icc (0:ℝ) 1) : Width (angles i D) := by
  refine ⟨1/↑(m+1:ℕ)+D*(1/↑(m+1:ℕ))-1/2,fun j => ?_⟩
  obtain ⟨hl,hu⟩ := hd
  by_cases hj : j = 0
  · simp [hj,angles,Transitions.lift,Lattice.move,hi.symm]
    constructor <;> linarith
  by_cases hk : j = i
  · simp [hk,angles,Transitions.lift,Lattice.move,hi]
    linarith
  simp [hj,hk,angles,Transitions.lift,Lattice.move]
  linarith

def segment (i : Fin (m+1)) (D : ℝ) : ℝ → SU (m+1) :=
  ray (generator (angles i D)) (one_parameter (zero_mean i D)).2.1

theorem shortest (hi : i ≠ 0) (hd : D ∈ Set.Icc (0:ℝ) 1) :
    Shortest (generator (angles i D)) ∧ Minimizing (generator (angles i D)) := by
  refine ⟨log_bound ?_,minimizing (zero_mean i D) (span hi hd)⟩
  obtain ⟨c,hc⟩ := span hi hd
  exact Radial.minimal_of_range (zero_mean i D) hc

theorem at_edge (i : Fin (m+1)) (D : ℝ) :
    atPoint i (basePoint m D).2 = pointAt m D := by
  apply Subtype.ext
  rw [atPoint_val]
  change root (m+1) 1 • point (Branches.center ((-D) • ei 0)) =
    point (Transitions.lift (0:Fin (m+1)) 1) * NormedSpace.exp (D • EdgeJets.axis m)
  rw [EdgeJets.axis,← generator_smul,exponential,center_mul,center_ei,neg_smul,smul_neg,neg_neg,
    show point (Transitions.lift (0:Fin (m+1)) 1) = root (m+1) 1 • 1 from scalar_eq _ _,
    smul_mul_assoc,one_mul]

theorem actual_edge (m : ℕ) (D : ℝ) : pointAt m D = Central.edge m 1 D := by
  apply Subtype.ext
  change point (Transitions.lift (0:Fin (m+1)) 1) * NormedSpace.exp (D • EdgeJets.axis m) =
    point (-Central.turns m 1 D)
  rw [EdgeJets.axis,← generator_smul,exponential,← point_add]
  congr 1
  funext i
  cases i using Fin.cases <;>
    simp [Transitions.lift,Lattice.move,Central.turns,Central.center] <;> ring
end
end HeatKernel.FirstFoot.Layer
