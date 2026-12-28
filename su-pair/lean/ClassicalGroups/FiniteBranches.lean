/-
The local Grassmannian classification at the first crossing in every degree at least fourteen.
-/
import ClassicalGroups.TurnValues
import ClassicalGroups.Exhaustion

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}

open scoped Matrix.Norms.L2Operator

theorem saddle_at (h : Turn (m+1) T) (hc : J 3 (K m T) < 0)
    (U : Set (Turns.SU (m+1))) (hu : U ∈ 𝓝 (Transitions.scalar (0:Fin (m+1)) 1)) :
    ∃ a ∈ U, ∃ b ∈ U, Weyl.density (π^2/T) a < Weyl.density (π^2/T) (Transitions.scalar (0:Fin (m+1)) 1) ∧
      Weyl.density (π^2/T) (Transitions.scalar (0:Fin (m+1)) 1) < Weyl.density (π^2/T) b := by
  have hp := (point_continuous m).continuousAt (x := 0)
  rw [← point_zero] at hu
  have he := hp.eventually hu
  have hn : ∀ᶠ x in 𝓝 (0:ℝ), pointAt m (-x) ∈ U := by
    exact (show Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) by simpa using
      (continuous_neg.continuousAt.tendsto (x := (0:ℝ)))).eventually he
  obtain ⟨x,hx,ha,hb⟩ := ((both_sides (EarlyPeak.K_analytic h.toRange) (first m h.pos)
    (EarlyPeak.second_zero h) hc).and (Eventually.filter_mono nhdsWithin_le_nhds (he.and hn))).exists
  rw [← point_zero]
  exact ⟨_,ha,_,hb,hx⟩

open Branches

theorem turning (h : Turn (m+1) T) :
    Turning (heat (0 : Fin (m+1)) (π^2/T)) := by
  apply heat_turn
  have hm := h.degree
  have ha := cubic_quartic h
  unfold EdgeJets.J at ha
  have hc (i j : Fin (m+1)) (hij : i ≠ j) :=
    crossing (by omega : 2 ≤ m+1) 0 (ShortTime.flip_pos h.pos) (h.critical_time 0) hij
  refine ⟨by omega,fun i j h => (hc _ _ h).1,fun i j h => (hc _ _ h).2,?_,?_⟩
  · intro i j hij
    have hd := ((heat 0 (π^2/T)).one_higher hij).1
    rw [singleton_eq h.pos,iteratedDeriv_comp_neg,neg_zero,smul_eq_mul] at hd
    exact pos_of_mul_pos_right (hd ▸ (show 0 < (-1:ℝ)^3 * iteratedDeriv 3 (EdgeJets.K m T) 0 by
      linarith [ha.1])) (by have := Branches.one_pos hij;positivity)
  intro i j hij
  have hd := ((heat 0 (π^2/T)).one_higher hij).2
  rw [singleton_eq h.pos,iteratedDeriv_comp_neg,neg_zero,smul_eq_mul] at hd
  exact pos_of_mul_pos_right (hd ▸ (show 0 < (-1:ℝ)^4 * iteratedDeriv 4 (EdgeJets.K m T) 0 by
    linarith [ha.2])) (by have := Branches.one_pos hij;positivity)

theorem local_classification (h : Turn (m+1) T) :
    Classification (0 : Fin (m+1)) (π^2/T) :=
  classify (flip_pos h.pos) (turning h)
end
end HeatKernel.FirstFoot.EarlyPeak
