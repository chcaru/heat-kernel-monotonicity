/-
Conditional formalization for su-mean.tex. Read the hypotheses below
and the scope statement in README.md before citing this result.
-/
import FirstFoot.FromMotion
import FirstFoot.Mixture

open Finset MeasureTheory Filter

namespace HeatKernel.FirstFoot

/-- The dynamical, quantitative and summation parts of the first-foot theorem.
Here p is the L₁ law, q and v are the two conditional marginals of Q, and
r i is the law of H tilted at Xᵢ. Neither the analytic identities nor the
phase signs used below have to be trusted by the kernel. They are hypotheses
and must be proved separately to obtain a theorem on heat determinants. -/
theorem mean_lt_one_of_analytic_data {n : ℕ} (m : Motion n) {T : ℝ} (ht : 0 < T)
    {p q v : IntegerLaw} {r : ℤ → IntegerLaw} {d g : ℤ → ℝ} {η : ℝ}
    (hg : Field signedBose (m.X T) (correction g))
    (hd : ∀ i, m.v T i / 2 = g i + foot n - (r i).mean)
    (hmix : p.Mixture q η d r)
    (hreg : HasSum (fun i => d i * (g i - 1)) (-η/2 * ((q.mean-1) + (v.mean-1))))
    (hη : 0 < η) (hH : q.mean < 1) (hV : 1 < v.mean)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (K : Ω → ℝ → ℝ)
    (hx : ∀ᵐ z ∂μ, InStrip n T (fun i : ℕ => m.X T i) (x z))
    (hk : ∀ᵐ z ∂μ, RatioKernel T (K z))
    (harc : HasSum (fun i : ℤ => d i * m.residual T g (i%n).toNat)
      (∫ z, ∑ i ∈ range n, K z (m.X T i - x z) * m.residual T g i ∂μ)) :
    p.mean < 1 := by
  rw [← p.tailMean_eq]
  refine mean_of_motion m ht (h := fun i => (r i).mean) hg hd p.tails.summable
    ?_ hreg hη (sub_neg.mpr hH) (sub_pos.mpr hV) μ x K hx hk harc
  rw [p.tailMean_eq]
  exact hmix.centered_mean

end HeatKernel.FirstFoot
