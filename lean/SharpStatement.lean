/-
Independent restatement of the right CDF and both sharp ranges.
-/
import FirstFoot.RightPaper
import FirstFoot.PivotDerivative

open HeatKernel.FirstFoot HeatKernel.FirstFoot.ThetaRows Finset Real Filter MeasureTheory
open scoped Topology

namespace SharpStatement
noncomputable section

variable {n m j : ℕ} {D T a b : ℝ}

theorem right_law (hj : j < n-1) (hn : n ≤ 2*j) (ht : 0 < T)
    (hD : (j:ℝ)/((n-1:ℕ):ℝ) ≤ D ∧ D < 1)
    (Y : ℤ → ℝ) (ho : StrictMono Y)
    (hp : ∀ i : ℤ, Y (i+↑(n-1:ℕ)) = Y i + 2*T)
    (hs : ∑ i ∈ range (n-1), Y i = ((n-1:ℕ):ℝ)*T)
    (hz : ∀ i, (Gaussian.common (n-1) (n-1)).eval T (Y i) = 0)
    (A : ℝ → ℤ → ℝ)
    (ha : ∀ y, 0 < y → y < 1 → ∀ x : ℝ, HasSum (fun k : ℤ => exp ((k+y)*x)*(A y k))
      ((Gaussian.bank (n-1) (n-1) y 1).eval T x)) :
    let cdf := fun q : IntegerLaw => ∀ i : ℤ,
      HasDerivAt (fun y => ∑' k : ℤ, if k ≤ j then
        (Edge.h (A y) (Y i) - k) * (A y k/A y j) * exp ((k-j:ℝ)*Y i) else 0)
        (-(∑' k : ℤ, if k ≤ i then q.mass k else 0)) D
    (∃! q, cdf q) ∧ ∀ q, cdf q →
      (∀ i, 0 < q.mass i) ∧ (j:ℝ) < (∑' i : ℤ, i*q.mass i) := by
  let hy : Lower (n-1) T Y := ⟨⟨ho,hp⟩,hs,hz⟩
  have he := Edge.Represents.of_expansion (m := n-1) (A := A) ha ht
  have hl := right_paper hj hn ht hD he
  exact ⟨⟨windingRight hj hn ht hD,hl.cdf (by omega) ht hy,fun q hq =>
    (right_paper_mean hj hn ht hD he (q := q) ⟨Y,hy,hq⟩).1⟩,
    fun q hq => (right_paper_mean hj hn ht hD he (q := q) ⟨Y,hy,hq⟩).2⟩

def Q (m j : ℕ) (y : ℝ) :=
  m*(cos (π*y)*π / sin (π*y)) - ((m:ℝ)-j)/y + j/(1-y)

def B (m j : ℕ) (y : ℝ) :=
  y^(m-j)*(1-y)^j / sin (π*y)^m

theorem endpoints (hm : 0 < m) (hj : j ≤ m) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    let F := Mixed.indexedCorrected m j
    Tendsto (fun t => deriv (fun y => log (F t y)) a) atTop (𝓝 (-Q m j a)) ∧
    Tendsto (fun t => F t b / F t a) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => F t b / F t a) atTop (𝓝 (B m j b / B m j a)) :=
  ⟨SliceLimit.end_slope hm hj ha (hab.trans hb), SlopeLimit.corrected_ratio j hm ha hb hab,
    SliceLimit.end_ratio hm hj ha (hab.trans hb) (ha.trans hab) hb⟩

theorem left (hj : 0 < j) (hn : 2*j+2 ≤ n)
    (hD : 0 < D ∧ D ≤ (j:ℝ)/((n-1:ℕ):ℝ)) :
    let f := fun t => if ht : 0 < t then
      (j:ℝ) - (∑' i : ℤ, i*(windingAt hj hn ht hD).mass i) else 0
    IntegrableOn f (Set.Ioi 0) ∧
      2 * (∫ t in Set.Ioi (0:ℝ), f t) = Q (n-1) j D ∧
      Set.BijOn (fun t => deriv (fun y => log (Mixed.indexedCorrected (n-1) j t y)) D)
        (Set.Ioi 0) (Set.Ioo (-Q (n-1) j D) 0) :=
  ⟨(left_integral hj hn hD).1,(left_integral hj hn hD).2,left_slope_range hj hn hD⟩

theorem right (hj : j < n-1) (hn : n ≤ 2*j)
    (hD : (j:ℝ)/((n-1:ℕ):ℝ) ≤ D ∧ D < 1) :
    let f := fun t => if ht : 0 < t then
      (∑' i : ℤ, i*(windingRight hj hn ht hD).mass i) - (j:ℝ) else 0
    IntegrableOn f (Set.Ioi 0) ∧
      2 * (∫ t in Set.Ioi (0:ℝ), f t) = -Q (n-1) j D ∧
      Set.BijOn (fun t => deriv (fun y => log (Mixed.indexedCorrected (n-1) j t y)) D)
        (Set.Ioi 0) (Set.Ioo 0 (-Q (n-1) j D)) :=
  ⟨(right_integral hj hn hD).1,(right_integral hj hn hD).2,right_slope_range hj hn hD⟩

theorem middle (hj : 0 < j) (ht : 0 < T) :
    let S := fun t => deriv (fun y => log (Mixed.indexedCorrected (2*j) j t y)) (1/2)
    S T = 0 ∧ HasDerivAt S 0 T := ⟨central_slope hj ht,central_mixed hj ht⟩

theorem left_ratio_exact (hj : 0 < j) (hn : 2*j+2 ≤ n)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ (j:ℝ)/((n-1:ℕ):ℝ)) :
    let F := Mixed.indexedCorrected (n-1) j
    Set.BijOn (fun t => F t b / F t a) (Set.Ioi 0) (Set.Ioo (B (n-1) j b / B (n-1) j a) 1) :=
  left_ratio_range hj hn ⟨ha,hab.le.trans hb⟩ ⟨ha.trans hab,hb⟩ hab

theorem right_ratio_exact (hj : j < n-1) (hn : n ≤ 2*j)
    (ha : (j:ℝ)/((n-1:ℕ):ℝ) ≤ a) (hab : a < b) (hb : b < 1) :
    let F := Mixed.indexedCorrected (n-1) j
    Set.BijOn (fun t => F t b / F t a) (Set.Ioi 0) (Set.Ioo 1 (B (n-1) j b / B (n-1) j a)) :=
  right_ratio_range hj hn ⟨ha,hab.trans hb⟩ ⟨ha.trans hab.le,hb⟩ hab

theorem coefficient {d : ℕ} (hm : 0 < d+j) (hD : 0 < D ∧ D < 1) :
    let C := fun n : ℕ => ∏ k ∈ range n, (k.factorial:ℝ)
    let P := fun y : ℝ => y^d*(1-y)^j
    let a := fun t y : ℝ =>
      exp ((j+y^2)*t) * Edge.coeff (d+j) t y j / (2*t)^(d*j)
    Tendsto (fun t => a t D) atTop (𝓝 (C d*C j*P D)) ∧
      Tendsto (fun t => deriv (a t) D) atTop (𝓝 (C d*C j*deriv P D)) :=
  ⟨SliceLimit.scaled_limit_exact hm hD.1 hD.2,SliceLimit.scaled_slope_limit hm hD.1 hD.2⟩

#print axioms coefficient
#print axioms right_law
#print axioms endpoints
#print axioms left
#print axioms right
#print axioms middle
#print axioms left_ratio_exact
#print axioms right_ratio_exact

end
end SharpStatement
