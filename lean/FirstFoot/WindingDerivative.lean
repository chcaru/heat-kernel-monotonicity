/-
Recover the defining derivative at each zero of the smaller product.
-/
import FirstFoot.SteinTail
import FirstFoot.PinnedLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

open Laurent

namespace Motion

variable {n m r : ℕ} {T : ℝ} {M : Motion n (slot+1)} {Y : Trajectory m}
  {Z : Trajectory r} {ht : 0 < T} {B : ℤ → ℝ} {b : ℝ}

theorem AdjacentMinor.at_zero (hw : M.AdjacentMinor Y Z ht B b) (j : ℤ) :
    Evaluates (Y.X T j-M.first T) (wronskian (M.P ht) B) 0 := by
  obtain ⟨v,hv⟩ := eval_bits (Z.row T ht) ht (M.first T) (Y.X T j)
  have he := (((eval_zero (Y.row T ht) ht (M.first T) j).mul hv).scale b)
  rw [zero_mul,mul_zero] at he
  unfold AdjacentMinor at hw
  rw [hw]
  exact he

def steinAt (M : Motion n (slot+1)) (Y : Trajectory m) (ht : 0 < T)
    (A : Deformation (M.P ht)) (j : ℤ) := A.tau (Y.X T j-M.first T)

theorem AdjacentMinor.derivative {A : Deformation (M.P ht)}
    (hw : M.AdjacentMinor Y Z ht A.B b) (j : ℤ) :
    HasDerivAt (M.steinAt Y ht A j) (-(M.pinned Y ht A.B j)) 0 := by
  obtain ⟨u,hu,hp,hd⟩ := eval_base (M.chart_row T ht).toOrderedLift ht (M.first T) (Y.X T j)
  have h := A.derivative hu hp hd (hw.at_zero j)
  rw [neg_sub] at h
  exact h

theorem AdjacentMinor.law_identity {A : Deformation (M.P ht)}
    (hw : M.AdjacentMinor Y Z ht A.B b) (j : ℤ) :
    -deriv (M.steinAt Y ht A j) 0 = M.pinned Y ht A.B j := by
  rw [(hw.derivative j).deriv,neg_neg]

end Motion

end
end HeatKernel.FirstFoot
