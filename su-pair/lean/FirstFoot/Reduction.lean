/-
The conditional sign theorem. The assumptions here make the unformalized
analytic inputs explicit. In particular the arc identity is an equality
of a sum and an integral. It is not an assumed sign for the periodic term.
-/
import FirstFoot.Pointwise
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Finset Real MeasureTheory

namespace HeatKernel.FirstFoot
noncomputable section

/-- Tail formula for the mean of an integrable integer-valued law. -/
def tailMean (cdf : ℤ → ℝ) : ℝ :=
  ∑' i : ℤ, ((if 0 ≤ i then (1:ℝ) else 0) - cdf i)

/-- The two series in the coefficient calculation. Here H and V are the
centered conditional means. The functions h and g are *not* centered. -/
structure Moments (n : ℕ) (cdf d h g : ℤ → ℝ) (b : ℕ → ℝ) (η H V : ℝ) : Prop where
  tails : Summable fun i : ℤ => (if 0 ≤ i then (1:ℝ) else 0) - cdf i
  mixture : HasSum (fun i => d i * (h i - 1)) (tailMean cdf - 1 - η * H)
  regular : HasSum (fun i => d i * (g i - 1)) (-η/2 * (H + V))
  adjacent : ∀ i, h i - 1 = ((n:ℝ)-1)/n * (g i - 1) - b (i % (n:ℤ)).toNat

variable {n : ℕ} {T : ℝ} {cdf d h g : ℤ → ℝ} {X b : ℕ → ℝ} {η H V : ℝ}

/-- Proposition 2.1 from the coefficient and adjacent-size identities.
The infinite sums are taken in the sense of `HasSum`. -/
theorem Moments.split (hm : Moments n cdf d h g b η H V) (hn : 4 ≤ n)
    {I : ℝ} (hI : HasSum (fun i : ℤ => d i * b (i % (n:ℤ)).toNat) I) :
    1 - tailMean cdf =
      η/2 * (((n:ℝ)-1)/n * V - ((n:ℝ)+1)/n * H) + I := by
  have h1 : HasSum (fun i => d i * (h i-1))
      (((n:ℝ)-1)/n * (-η/2 * (H+V)) - I) := by
    refine ((hm.regular.mul_left (((n:ℝ)-1)/n)).sub hI).congr_fun ?_
    intro i
    rw [hm.adjacent]
    ring
  have he := hm.mixture.unique h1
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  field_simp at he ⊢
  linarith only [he]

/-- The integral of the finite-period pairing. The measure absorbs the
positive element sin(theta) times (-dJ) divided by 2π. -/
theorem arc_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (K : Ω → ℝ → ℝ)
    (hs : Sites n T X) (hb : BlockSigns n b)
    (hx : ∀ᵐ z ∂μ, InStrip n T X (x z)) (hk : ∀ᵐ z ∂μ, RatioKernel T (K z))
    (hc : X (n-2)-X 1 < X 1-X 0 →
      n = 4 ∧ ShortControl (X (n-2)-X 1) (X 1-X 0) b) :
    0 ≤ ∫ z, ∑ i ∈ range n, K z (X i - x z) * b i ∂μ := by
  apply integral_nonneg_of_ae
  exact (hx.and hk).mono fun _ hz => pointwise hs hz.1 hz.2 hb hc

/-- E[L₁] < 1 conditional on the analytic identities and inequalities
listed here. The input `harc` corresponds to Theorem 6.1. -/
theorem mean_lt_one_of_inputs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (K : Ω → ℝ → ℝ)
    (hs : Sites n T X) (hb : BlockSigns n b)
    (hx : ∀ᵐ z ∂μ, InStrip n T X (x z)) (hk : ∀ᵐ z ∂μ, RatioKernel T (K z))
    (hc : X (n-2)-X 1 < X 1-X 0 →
      n = 4 ∧ ShortControl (X (n-2)-X 1) (X 1-X 0) b)
    (hm : Moments n cdf d h g b η H V)
    (hη : 0 < η) (hH : H < 0) (hV : 0 < V)
    (harc : HasSum (fun i : ℤ => d i * b (i % (n:ℤ)).toNat)
      (∫ z, ∑ i ∈ range n, K z (X i - x z) * b i ∂μ)) :
    tailMean cdf < 1 := by
  apply sub_pos.mp
  rw [hm.split hs.degree harc]
  refine add_pos_of_pos_of_nonneg ?_ (arc_nonneg μ x K hs hb hx hk hc)
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by have := hs.degree; omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (0:ℝ) < n-1 := by linarith
  have hneg := mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < ((n:ℝ)+1)/n) hH
  exact mul_pos (by positivity) (sub_pos.mpr (hneg.trans (by positivity)))

end
end HeatKernel.FirstFoot
