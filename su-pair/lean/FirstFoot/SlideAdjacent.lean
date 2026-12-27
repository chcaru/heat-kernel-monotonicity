/-
The indexed adjacent relation keeps the residual on its original site and centers the winding at one.
-/
import FirstFoot.SlideField

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n p : ℕ} (m : Motion n (p+1)) {T : ℝ} {g h : ℤ → ℝ}

def splitCost := ((p:ℝ)+1-((n:ℝ)-1)*m.turn.val)/n

theorem splitCost_nonneg : 0 ≤ m.splitCost := by
  have hd := m.turn.scaled_index m.degree
  push_cast at hd
  exact div_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg _)

def siteCost (m : Motion n (p+1)) (T : ℝ) (g : ℤ → ℝ) (i : ℤ) :=
  m.residual T (restore p g) ((i+p)%n).toNat

theorem local_adjacent (ht : 0 < T) (hg : Field signedBose (m.localX T) (correction g))
    (hd : ∀ i, m.localV T i / 2 = g i + m.turn.val - h i) (i : ℤ) :
    h i - 1 = ((n:ℝ)-1)/n * (g i-1) - m.siteCost T g i - m.splitCost := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := m.degree; omega)
  have he : h i = g i + m.turn.val - m.localV T i / 2 := by linarith only [hd i]
  rw [he,siteCost,m.residual_mod ht (restore_field (p := p) hg)]
  unfold correction restore u baseSpeed splitCost localV slide
  rw [add_sub_cancel_right]
  push_cast
  field_simp
  ring

end Motion

end
end HeatKernel.FirstFoot
