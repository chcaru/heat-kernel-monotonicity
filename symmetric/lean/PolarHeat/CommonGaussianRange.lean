/-
Combine the two comparisons with a single shrinkable constant.
-/
import PolarHeat.SharpEstimate

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Riemann
noncomputable section
open Real

variable {d t R C u k m r A B : ℝ} {n : ℕ}

variable {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ} {x : X}

def rangeConstant (A B C R ρ : ℝ) :=
  min (min R (Real.sqrt R)) (min ρ (min (1/(4*B)) (A/(2*C+1))))

lemma positive_range {ρ : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 ≤ C)
    (hr : 0 < R) (hp : 0 < ρ) : 0 < rangeConstant A B C R ρ := by
  unfold rangeConstant
  positivity

set_option maxHeartbeats 450000 in
theorem sharp_of_bounds {ρ : ℝ} {f : X → ℝ}
    (ht : 0 < t) (hs : t ≤ 1/8) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (ha : 0 < A) (hb : 0 < B) (hR : 0 < R) (hp : 0 < ρ)
    (hm : A ≤ m) (hm' : m ≤ B) (hk : ∀ y, 0 ≤ K t y x)
    (hu : ∀ y, 0 ≤ f y ∧ f y ≤ C * comparisonWeight d t (dist y x ^ 2))
    (hl : ∀ y, dist y x ≤ ρ → comparisonWeight d t (dist y x ^ 2) / 2 ≤ f y)
    (he : ∀ y, |f y - K t y x*m| ≤ t^(n+1)*f y + t * exp (-R/(4*t))) :
    Sharp K d (rangeConstant A B C R ρ) t x := by
  let b := rangeConstant A B C R ρ
  have hb' : b ≤ min (min R (Real.sqrt R)) (min ρ (min (1/(4*B)) (A/(2*C+1)))) := le_rfl
  simp only [le_min_iff] at hb'
  have hpos : 0 < b := positive_range ha hb hc hR hp
  refine ⟨ht,fun y => ⟨?_,fun hy => ?_⟩⟩
  · have h₁ := Comparison.upper ht hs hd hc ha hm (hk y) (hu y).1 (hu y).2 (he y)
    refine (mul_le_mul_of_nonneg_right hb'.2.2.2 (abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_)
    rw [← mul_assoc,div_mul_div_cancel₀ (by positivity : 2*C+1 ≠ 0),div_self ha.ne',one_mul]
    exact Comparison.mono d ht (min_le_min_left _ hb'.1.1)
  have hr := (le_sqrt (dist_nonneg (x := y) (y := x)) hR.le).mp (hy.trans hb'.1.2)
  exact (mul_le_mul_of_nonneg_right hb'.2.2.1 (by unfold comparisonWeight;positivity)).trans
    (Comparison.lower ht hs hd hb hm' (hk y) hr (hl y (hy.trans hb'.2.1)) (he y))
end
end PolarHeat.Riemann
