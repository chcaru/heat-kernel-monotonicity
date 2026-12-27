/-
Regular parts at a maximum reflected center and tilted means above every center.
-/
import FirstFoot.TiltLaw
import FirstFoot.PhaseSigns

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

variable {X Y g : ℤ → ℝ} {i : ℤ} {x y c M N : ℝ}

theorem regular_pair (hs : StrictMono X) (hg : Field signedBose X (correction g))
    (hm : ∀ k, pairCenter X 1 k ≤ pairCenter X 1 i) :
    g i+g (1-i) ≤ 2 := by
  have he := (hg i).add ((reverseLabel 1).hasSum_iff.mpr (hg (1-i)))
  suffices 0 ≤ correction g i+correction g (1-i) by
    unfold correction at this
    push_cast at this
    linarith only [this]
  apply he.nonneg
  intro k
  change 0 ≤ signedBose (X k-X i)+signedBose (X (1-k)-X (1-i))
  have h := hm k
  unfold pairCenter at h
  rcases lt_trichotomy i k with hk|hk|hk
  · have hd := sub_pos.mpr (hs hk)
    have hf := sub_pos.mpr (hs (show 1-k < 1-i by omega))
    rw [← neg_sub (X (1-i)) (X (1-k)),signedBose_neg, signedBose_pos hd,signedBose_pos hf]
    linarith only [bose_anti hd hf (by linarith only [h])]
  · simp [hk]
  have hd := sub_pos.mpr (hs hk)
  have hf := sub_pos.mpr (hs (show 1-i < 1-k by omega))
  rw [← neg_sub (X i) (X k),signedBose_neg,signedBose_pos hd,signedBose_pos hf]
  linarith only [bose_anti hf hd (by linarith only [h])]

theorem logistic_pair (x y : ℝ) (hxy : x+y ≤ 0) :
    1 ≤ 1/(1+exp x)+1/(1+exp y) := by
  have h := exp_le_one_iff.mpr hxy
  rw [exp_add] at h
  field_simp
  linarith only [h]

theorem tilted_pair (hc : Covered Y c) (hxy : 2*c ≤ x+y)
    (h1 : TiltMean Y x M) (h2 : TiltMean Y y N) : 2 ≤ M+N := by
  have he := HasSum.add h1 ((reverseLabel 1).hasSum_iff.mpr h2)
  suffices 0 ≤ M-1+(N-1) by linarith only [this]
  apply he.nonneg
  intro k
  change 0 ≤ tiltTerm Y x k + tiltTerm Y y (1-k)
  have h := logistic_pair (Y k-x) (Y (1-k)-y) (by linarith only [hc k,hxy])
  rw [tiltTerm,tiltTerm,logistic,logistic]
  split_ifs <;> first | omega | linarith only [h]

namespace Motion

variable {n : ℕ} {T : ℝ} (m : Motion n (slot+1))

theorem cover (ht : 0 < T) : Covered (m.chart.X T) (m.first T) := by
  intro i
  have h := (m.chart_range ht i).2
  unfold first pairCenter at *
  linarith only [h]

theorem inside (ht : 0 < T) : Inside (m.chart.X T) (m.first T) := by
  have h := (m.chart_row T ht).strict (show (0:ℤ) < 1 by decide)
  simp only [Inside,first,pairCenter,sub_self]
  constructor <;> linarith only [h]

end Motion

end
end HeatKernel.FirstFoot
