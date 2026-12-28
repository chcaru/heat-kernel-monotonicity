/-
Transfer the physical third and fourth edge derivatives to the diagonal collision jets.
-/
import ClassicalGroups.CenterSlope

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


theorem Family.same_column (F : Family n) (i j : Fin n) :
    along F.val 0 (column i) = along F.val 0 (column j) := by
  funext r
  have he := F.symm (Equiv.swap i j) (0+r • column i)
  rw [perm_line,perm_zero,perm_column,Equiv.swap_apply_left] at he
  exact he.symm

theorem singleton_eq {m : ℕ} {T : ℝ} (ht : 0 < T) (i : Fin (m+1)) :
    along (heat 0 (π^2/T)).val 0 (column i) = fun r => EdgeJets.K m T (-r) := by
  rw [Family.same_column _ i 0,EdgeJets.K_space m ht]
  funext r
  rw [along,column,heat_line]
  simp only [Prod.fst_zero,Prod.snd_zero,time_zero (ShortTime.flip_pos ht),atPoint_zero,
    EdgeJets.axis,center_ei,show generator (-Transitions.lift (0:Fin (m+1)) 1) =
      -generator (Transitions.lift 0 1) by
        simpa using generator_smul (-1) (Transitions.lift (0:Fin (m+1)) 1),
    smul_neg,neg_smul]

structure Central (F : Family n) : Prop where
  hn : 5 ≤ n
  zero : ∀ i j, i ≠ j → F.A i j 0 = 0
  crossing : ∀ i j, i ≠ j → D (clock n) (F.A i j) 0 < 0
  cubic : ∀ i j, i ≠ j → 0 < F.da i j i
  quartic : ∀ i j, i ≠ j → 0 < F.ha i j i i

abbrev chosenTime (m : ℕ) := π^2 / EdgeJets.selected m
abbrev chosen (m : ℕ) := heat (0 : Fin (m+1)) (chosenTime m)

theorem central : ∀ᶠ m : ℕ in atTop, Central (chosen m) := by
  filter_upwards [EdgeJets.at_peak,EdgeJets.cubic_quartic,eventually_ge_atTop 4] with m h ha hm
  have hc (i j : Fin (m+1)) (hij : i ≠ j) :=
    crossing h.plateau.hn 0 (ShortTime.flip_pos h.pos) (h.critical 0) hij
  refine ⟨by omega,fun i j h => (hc _ _ h).1,fun i j h => (hc _ _ h).2,?_,?_⟩
  · intro i j hij
    have hd := ((chosen m).one_higher hij).1
    rw [chosen,chosenTime,singleton_eq h.pos,iteratedDeriv_comp_neg,neg_zero,smul_eq_mul] at hd
    exact pos_of_mul_pos_right (hd ▸ (show 0 < (-1:ℝ)^3 * iteratedDeriv 3 (EdgeJets.H m) 0 by
      linarith [ha.1])) (by have := one_pos hij;positivity)
  intro i j hij
  have hd := ((chosen m).one_higher hij).2
  rw [chosen,chosenTime,singleton_eq h.pos,iteratedDeriv_comp_neg,neg_zero,smul_eq_mul] at hd
  exact pos_of_mul_pos_right (hd ▸ (show 0 < (-1:ℝ)^4 * iteratedDeriv 4 (EdgeJets.H m) 0 by
    linarith [ha.2])) (by have := one_pos hij;positivity)
end
end HeatKernel.FirstFoot.Branches
