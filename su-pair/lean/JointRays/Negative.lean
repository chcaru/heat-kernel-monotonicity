/-
The order-independent subtraction cancels between two samples. At
sufficiently negative orders every fixed pair of positive, distinct
distances has the closer point strictly higher.
-/
import JointRays.Distance

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {B : Fin d → Mat n} {x y z : SU n} {p : ℝ}

theorem difference (hn : 2 ≤ n) (h : Axes B) (hy : x ≠ y) (hz : x ≠ z)
    (hp : 0 < p) :
    orderKernel (-p) (x⁻¹*y) - orderKernel (-p) (x⁻¹*z) = raw p x y - raw p x z := by
  obtain ⟨hi,hy'⟩ := order_integral hn (-p) (inv_mul_eq_one.not.mpr hy)
  obtain ⟨hj,hz'⟩ := order_integral hn (-p) (inv_mul_eq_one.not.mpr hz)
  have he := integral_sub (raw_int hn h hy hp) (raw_int hn h hz hp)
  unfold rayVolume at he
  rw [hy',hz',← integral_sub hi hj,raw,raw,← he]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [heat]
  ring

theorem fixed_pair (hn : 2 ≤ n) (h : Axes B)
    (hy : 0 < h.space.dist x y) (hz : h.space.dist x y < h.space.dist x z) :
    ∀ᶠ p in atTop, orderKernel (-p) (x⁻¹*z) < orderKernel (-p) (x⁻¹*y) := by
  letI := h.space
  letI := h.space.toPseudoMetricSpace
  have hy' : x ≠ y := dist_pos.mp hy
  have hz' : x ≠ z := dist_pos.mp (hy.trans hz)
  obtain ⟨c,hc,hc'⟩ := exists_between
    (show (h.space.dist x y)^2/4 < (h.space.dist x z)^2/4 by nlinarith)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (distance_limit hn h hy').eventually (gt_mem_nhds hc),
    (distance_limit hn h hz').eventually (lt_mem_nhds hc')] with p hp h₁ h₂
  rw [← sub_pos,difference hn h hy' hz' hp]
  exact sub_pos.mpr ((rate_strict hn h hy' hz' hp).mp (lt_trans h₁ h₂))

def Opposite (h : Axes B) (x : SU n) (E : Set ℝ) : Prop :=
  ∃ y z : SU n, 0 < h.space.dist x y ∧ h.space.dist x y < h.space.dist x z ∧
    ∀ β ∈ E, orderKernel β (x⁻¹*y) ≤ orderKernel β (x⁻¹*z)

theorem necessary_lower (hn : 2 ≤ n) (h : Axes B) (x : SU n) {E : Set ℝ}
    (hh : Opposite h x E) : BddBelow E := by
  obtain ⟨_,_,hy,hz,hh⟩ := hh
  obtain ⟨p,hp⟩ := eventually_atTop.1 (fixed_pair hn h hy hz)
  refine ⟨-p,fun β hβ => le_of_not_gt fun he => ?_⟩
  have hs := hp (-β) (by linarith)
  rw [neg_neg] at hs
  exact hs.not_ge (hh _ hβ)

end
end HeatKernel.FirstFoot.JointRays
