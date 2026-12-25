/-
Two different turns in front of a single repeated turn.
-/
import FirstFoot.LatCluster

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {a b c : ℝ}

def two (d : ℕ) (a b c : ℝ) : Vec (d+2) :=
  Fin.cons a (Fin.cons b (fun _ => c))

theorem pattern_two (d : ℕ) (hab : ¬ wall (a-b)) (hac : ¬ wall (a-c))
    (hbc : ¬ wall (b-c)) :
    orders (two d a b c) = pattern d ∧
    normal (two d a b c) = constant d*delta (two d a b c) := by
  let u : Vec (d+1) := Fin.cons b (fun _ => c)
  have h1 : ∀ j, ¬ wall (a-u j) := by
    intro j
    cases j using Fin.cases <;> simp [u,hab,hac]
  have h2 : ∀ j, ¬ wall (b-(fun _ : Fin d => c) j) := fun _ => hbc
  have hn : (1 : Fin (d+2)) = (0 : Fin (d+1)).succ := rfl
  constructor
  · rw [two,orders_fresh a u h1]
    unfold u
    rw [orders_fresh _ _ h2,orders_const]
    rfl
  rw [two,normal_fresh a u h1]
  unfold u
  rw [normal_fresh _ _ h2,normal_const,Fin.prod_univ_succ]
  simp only [delta,hn,Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,Fintype.card_fin,
    mul_pow]
  ring

theorem unit_wall {x : ℝ} (h : 0 < x) (k : x < 1) : ¬ wall x :=
  Mixed.sine h k |>.ne'

theorem negative_wall {x : ℝ} (h : -1 < x) (k : x < 0) : ¬ wall x := by
  have hh := unit_wall (neg_pos.mpr k) (by linarith only [h])
  intro hx
  apply hh
  rw [wall,mul_neg,sin_neg,show sin (π*x) = 0 from hx,neg_zero]

end Lattice

end
end HeatKernel.FirstFoot
