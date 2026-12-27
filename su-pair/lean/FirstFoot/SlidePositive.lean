/-
The wider strip contains every indexed contour, in the original coordinates.
-/
import FirstFoot.SlideWeights
import FirstFoot.WideStrip

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open MeasureTheory
variable {n p : ℕ} (m : Motion n (p+1)) {T : ℝ} {g d : ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}

theorem local_sum (ht : 0 < T) (hg : Field signedBose (m.localX T) (correction g))
    {z : ℝ} {K : ℝ → ℝ} (hk : RatioKernel T K)
    (hx : m.leftEnd T ≤ z ∧ z ≤ m.localX T 1) :
    0 ≤ ∑ i ∈ range n, K (m.X T i-z) * m.residual T (restore p g) i := by
  have hn := m.turn.index
  have hl : m.X T 0+m.X T (↑(n-1:ℕ)) ≤ 2*(z+T) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,(m.row T ht).end_one]
    have h := hx.1
    rw [leftEnd,pairCenter,sub_zero] at h
    linarith only [h]
  refine m.extended_weighted (h := (n-2)/2) ht hl (restore_field (p := p) hg) hk
    (by omega) (hx.2.trans ?_)
  exact (m.row T ht).strict.monotone (show 1+(p:ℤ) ≤ ↑((n-2)/2:ℕ) by omega)

theorem weighted_cost (ht : 0 < T) (hg : Field signedBose (m.localX T) (correction g))
    (ha : ArcWeights (m.localX T) d μ x θ) (hd : Summable d)
    (hx : ∀ᵐ z ∂μ, m.leftEnd T ≤ x z ∧ x z ≤ m.localX T 1) :
    ∃ c : ℝ, 0 ≤ c ∧ HasSum (fun i => d i * m.siteCost T g i) c := by
  refine ⟨_,?_,m.indexed_fold ht g ha hd⟩
  apply integral_nonneg_of_ae
  filter_upwards [ha.angle,hx] with z hz hs
  exact m.local_sum ht hg ((Circle.valid_cos hz).kernel ht) hs

end Motion

end
end HeatKernel.FirstFoot
