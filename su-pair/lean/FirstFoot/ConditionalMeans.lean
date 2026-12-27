/-
The two conditional marginals. Each law starts at the centered exponent.
-/
import FirstFoot.AcrossSizes

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}


open IntegerLaw

structure TripleLaw where
  H : IntegerLaw
  V : IntegerLaw
  R : IntegerLaw
  h0 : 0 < H.mass 0
  v0 : 0 < V.mass 0
  r0 : 0 < R.mass 0

namespace TripleLaw

variable (q : TripleLaw)

def conditionalH : IntegerLaw :=
  (q.H.givenZero (q.V.plus q.R) (hit_pos _ _ q.h0 (zero_plus q.v0 q.r0))).shift 1

def conditionalV : IntegerLaw :=
  (q.V.givenZero (q.H.plus q.R) (hit_pos _ _ q.v0 (zero_plus q.h0 q.r0))).shift 1

theorem signs (hv : q.V.Reference) (hr : q.R.Reference)
    (hs : ∀ θ ∈ Set.Ioo 0 π, q.H.oddPart θ < 0 ∧ (q.H.plus q.R).oddPart θ < 0) :
    q.conditionalH.mean < 1 ∧ 1 < q.conditionalV.mean := by
  unfold conditionalH conditionalV
  rw [mean_shift,mean_shift,Int.cast_one]
  constructor
  · exact add_lt_of_neg_left _ (given_negative _ (hv.plus hr) (fun θ hθ => (hs θ hθ).1))
  exact lt_add_of_pos_left _ (given_positive _ hv (fun θ hθ => (hs θ hθ).2))

end TripleLaw

namespace Motion

variable {n m r : ℕ} {T : ℝ} (M : Motion n (slot+1)) (Y : Trajectory m) (Z : Trajectory r)

def triple (ht : 0 < T) : TripleLaw where
  H := (Y.row T ht).bits ht (M.first T)
  V := (Z.row T ht).bits ht (M.first T)
  R := (M.chart_row T ht).toOrderedLift.poles ht (M.inside ht)
  h0 := (Y.row T ht).bits_zero ht _
  v0 := (Z.row T ht).bits_zero ht _
  r0 := (M.chart_row T ht).toOrderedLift.poles_zero ht _

def tilts (ht : 0 < T) (i : ℤ) : IntegerLaw := (Y.row T ht).tilt ht (M.chart.X T i)

theorem conditional_at (ht : 0 < T) (hf : Folded m (Y.X T) 1)
    (hc : ∀ i, pairCenter (Y.X T) (-1) i < M.first T)
    (hz : Adjacent (M.turn.val) M.chart Z)
    {g : ℤ → ℝ} (hg : Field signedBose (M.chart.X T) (correction g))
    (hd : ∀ i, M.chart.v T i/2 = g i+M.turn.val-(M.tilts Y ht i).mean) :
    (M.triple Y Z ht).conditionalH.mean < 1 ∧ 1 < (M.triple Y Z ht).conditionalV.mean := by
  have hcZ := M.next_cover hz (fun _ h => M.cover h) ht
  apply TripleLaw.signs
  · exact (Z.row T ht).bits_ref ht hcZ
  · exact (M.chart_row T ht).toOrderedLift.poles_ref ht (M.inside ht) (M.cover ht)
  intro θ hθ
  have hs := M.indexed_signs Y ht hf hc hg hd (fun i => (Y.row T ht).tilt_mean ht _) hθ
  have hH := (Y.row T ht).bits_face ht (M.first T) hθ
  have hR := (M.chart_row T ht).toOrderedLift.poles_face ht (M.inside ht) hθ
  exact ⟨hH.negative hs.1,(hH.plus hR).negative hs.2⟩

theorem conditional_signs (M : Motion n) (Y : Trajectory m) (Z : Trajectory r) (ht : 0 < T) (hm : 3 ≤ m) (hy : Y.flatEnd)
    (hz : Adjacent (M.turn.val) M.trajectory Z)
    {g : ℤ → ℝ} (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i/2 = g i+M.turn.val-(M.tilts Y ht i).mean) :
    (M.triple Y Z ht).conditionalH.mean < 1 ∧ 1 < (M.triple Y Z ht).conditionalV.mean := by
  exact M.conditional_at Y Z ht (Y.flat_fold hm hy ht) (M.reciprocal_below Y ht hy) hz hg hd

end Motion

end
end HeatKernel.FirstFoot
