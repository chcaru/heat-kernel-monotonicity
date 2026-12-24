/-
A short consumer of the published theorem. This file imports the library
and restates the claims without using the bundled mean or CDF as goals.
Run from lean/ with lake env lean FirstFootStatement.lean.
-/
import FirstFoot

open Finset
open HeatKernel.FirstFoot HeatKernel.FirstFoot.ThetaRows

namespace FirstFootStatement

variable {n : ℕ} {T : ℝ}

/-- The ordered lift and law exist independently of any bound on the mean. -/
theorem existence (hn : 4 ≤ n) (ht : 0 < T) :
    (∃! Y, Lower (n-1) T Y) ∧ (∃! p, FirstLaw (n-1) ht p) :=
  ⟨DualHeat.lower_exists_unique (by omega) ht, first_law_exists_unique hn ht⟩

/-- The lower determinant has m = n−1 confluent zero turns.
The tail is differentiated in a displacement from D = 1/m. -/
theorem cdf (hn : 4 ≤ n) (ht : 0 < T) (Y : ℤ → ℝ)
    (ho : StrictMono Y) (hp : ∀ i : ℤ, Y (i+↑(n-1:ℕ)) = Y i + 2*T)
    (hs : ∑ i ∈ range (n-1), Y i = ((n-1:ℕ):ℝ)*T)
    (hz : ∀ i, (Gaussian.common (n-1) (n-1)).eval T (Y i) = 0) (j : ℤ) :
    HasDerivAt (Gaussian.tau (n-1) ht (Y j))
      (-(∑' k : ℤ, if k ≤ j then (L₁ hn ht).mass k else 0)) 0 :=
  L₁_cdf hn ht ⟨⟨ho,hp⟩,hs,hz⟩ j

/-- No data about zeros, a law or its moments are required from the caller. -/
theorem conclusion (hn : 4 ≤ n) (ht : 0 < T) :
    (∀ j, 0 < (L₁ hn ht).mass j) ∧ HasSum (L₁ hn ht).mass 1 ∧
    Summable (fun j : ℤ => |(j:ℝ)*(L₁ hn ht).mass j|) ∧
    (∑' j : ℤ, (j:ℝ)*(L₁ hn ht).mass j) < 1 :=
  ⟨(first_mean_of_law hn (L₁_spec hn ht)).1, (L₁ hn ht).probability,
    (L₁ hn ht).integrable.abs, mean_lt_one hn ht⟩

#print axioms existence
#print axioms cdf
#print axioms conclusion

end FirstFootStatement
