/-
An unconditional uniform bound for each left segment, including its projection.
-/
import FirstFoot.IndexedLaw
import FirstFoot.DualAll

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open ThetaRows

variable {m n p j : ℕ} {D T : ℝ}

theorem flat_comparator (hm : 3 ≤ m) : ∃ W : Trajectory m, W.flatEnd := by
  let d : EdgeTurn (m+1) := .projection (by omega)
  have hr := DualHeat.rotor_ne d.pos (by linarith only [d.half (by omega)])
  obtain ⟨Y,X,Z,hy,hx,hz⟩ := products_at d (fun r _ => DualHeat.all_turns (by omega) hr r) hm
  let a := (Terminal.data hm d hy hx hz).wr.cooling.triple
  exact ⟨a.lower,a.flat⟩

theorem indexed_turn (hm : 3 ≤ m) (d : EdgeTurn (m+1) (p+1)) (ht : 0 < T) :
    ∃ q : IntegerLaw, LawFrom m p ht d.val q ∧
      (∀ r, LawFrom m p ht d.val r → r = q) ∧ q.Full ∧ q.mean < (p:ℝ)+1 := by
  have hr := DualHeat.rotor_ne d.pos (by linarith only [d.half (by omega)])
  obtain ⟨W,hw⟩ := flat_comparator (show 3 ≤ m+1 by omega)
  obtain ⟨q,hq,hf,he⟩ := indexed_products hm d W hw
    (fun r _ => DualHeat.all_turns (by omega) hr r) ht
  exact ⟨q,hq,fun _ h => h.unique (DualHeat.lower_exists_unique (by omega) ht) hq,hf,he⟩

def leftInterval (n j : ℕ) := Set.Ioc (0:ℝ) ((j:ℝ) / ((n-1:ℕ):ℝ))

def leftTurn (_hj : 0 < j) (hn : 2*j+2 ≤ n) (hD : D ∈ leftInterval n j) :
    EdgeTurn (n-1+1) j where
  val := D
  pos := hD.1
  le_projection := by rw [Nat.cast_succ,add_sub_cancel_right]; exact hD.2
  index := by omega

theorem left_open (hj : 0 < j) (hn : 2*j+2 ≤ n) (hD : D ∈ leftInterval n j) :
    0 < D ∧ D < 1 := by
  let d := leftTurn hj hn hD
  exact ⟨d.pos,show d.val < 1 by linarith only [d.half (by omega)]⟩

theorem left_segment (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) (hD : D ∈ leftInterval n j) :
    ∃ q : IntegerLaw, LawFrom (n-1) (j-1) ht D q ∧
      (∀ r, LawFrom (n-1) (j-1) ht D r → r = q) ∧ q.Full ∧ q.mean < j := by
  cases j with
  | zero => omega
  | succ p =>
    rw [Nat.succ_sub_one,Nat.cast_succ]
    exact indexed_turn (by omega) (leftTurn hj hn hD) ht

end
end HeatKernel.FirstFoot
