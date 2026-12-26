/-
A consumer of the indexed mean theorem. Both the defining derivative
and the expectation use the original integer labels.
-/
import FirstFoot.IndexedMonotone

open HeatKernel.FirstFoot HeatKernel.FirstFoot.ThetaRows Finset Real

namespace IndexedStatement

variable {n j : ℕ} {D T : ℝ}

theorem law (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T)
    (hD : 0 < D ∧ D ≤ (j:ℝ)/((n-1:ℕ):ℝ))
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
      (∀ i, 0 < q.mass i) ∧ (∑' i : ℤ, i*q.mass i) < (j:ℝ) := by
  let hy : Lower (n-1) T Y := ⟨⟨ho,hp⟩,hs,hz⟩
  have he := Edge.Represents.of_expansion (m := n-1) (A := A) ha ht
  have hl := left_paper hj hn ht hD he
  exact ⟨⟨windingAt hj hn ht hD,hl.cdf (by omega) ht hy,fun q hq =>
    (left_paper_mean hj hn ht hD he (q := q) ⟨Y,hy,hq⟩).1⟩,
    fun q hq => (left_paper_mean hj hn ht hD he (q := q) ⟨Y,hy,hq⟩).2⟩

theorem projection (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T) :
    (∑' i : ℤ, i*(winding hj hn ht).mass i) < (j:ℝ) := mean_lt_index hj hn ht

theorem comparison (hj : 0 < j) (hn : 2*j+2 ≤ n) (ht : 0 < T)
    (hD : 0 < D ∧ D ≤ (j:ℝ)/((n-1:ℕ):ℝ)) :
    let F := Mixed.indexedCorrected (n-1) j
    HasDerivAt (fun t => deriv (fun y => log (F t y)) D)
      (2*((∑' i : ℤ, i*(windingAt hj hn ht hD).mass i)-j)) T ∧
    deriv (fun t => deriv (fun y => log (F t y)) D) T < 0 ∧
    StrictAntiOn (F T) (Set.Ioc 0 ((j:ℝ)/((n-1:ℕ):ℝ))) :=
  ⟨left_mixed hj hn ht hD,left_mixed_neg hj hn ht hD,left_strictAntiOn hj hn ht⟩

theorem rectangle (hj : 0 < j) (hn : 2*j+2 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hb : a < b) (hc : b ≤ (j:ℝ)/((n-1:ℕ):ℝ)) :
    StrictAntiOn (fun t => Mixed.indexedCorrected (n-1) j t b /
      Mixed.indexedCorrected (n-1) j t a) (Set.Ioi 0) :=
  left_ratio hj hn ⟨ha,hb.le.trans hc⟩ ⟨ha.trans hb,hc⟩ hb

#print axioms law
#print axioms comparison
#print axioms rectangle
#print axioms projection

end IndexedStatement
