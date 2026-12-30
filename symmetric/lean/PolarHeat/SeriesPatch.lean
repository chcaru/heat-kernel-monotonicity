/-
Differentiating a series on an open connected patch with a uniform first derivative majorant.
-/
import PolarHeat.SpectralTime

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {a : E} {F : ι → E → ℝ} {f : E → ℝ}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : ι → E → Y} {g : E → Y} {U : Set E} {u : ι → ℝ}

theorem local_series (ho : IsOpen U) (hp : IsPreconnected U) (hu : Summable u)
    (hs : ∀ x ∈ U, HasSum (fun i => G i x) (g x))
    (hd : ∀ i x, x ∈ U → DifferentiableAt ℝ (G i) x)
    (hb : ∀ i x, x ∈ U → ‖fderiv ℝ (G i) x‖ ≤ u i) (x : E) (hx : x ∈ U) :
    DifferentiableAt ℝ g x ∧ HasSum (fun i => fderiv ℝ (G i) x) (fderiv ℝ g x) := by
  have h := hasFDerivAt_tsum_of_isPreconnected (f := G) (f' := fun i => fderiv ℝ (G i))
    hu ho hp (fun i z hz => (hd i z hz).hasFDerivAt) hb hx (hs x hx).summable hx
  have he : g =ᶠ[𝓝 x] (fun z => ∑' i, G i z) := by
    filter_upwards [ho.mem_nhds hx] with z hz using (hs z hz).tsum_eq.symm
  have hh := h.congr_of_eventuallyEq he
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.fderiv]
  exact (Summable.of_norm_bounded hu (fun i => hb i x hx)).hasSum

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
theorem continuous_series (hu : Summable u) (hs : ∀ x ∈ U, HasSum (fun i => G i x) (g x))
    (hc : ∀ i, ContinuousOn (G i) U) (hb : ∀ i x, x ∈ U → ‖G i x‖ ≤ u i) :
    ContinuousOn g U :=
  (continuousOn_tsum (f := G) hc hu hb).congr (fun z hz => (hs z hz).tsum_eq.symm)

omit [CompleteSpace Y] in
lemma local_c1 (ho : IsOpen U) (hd : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hc : ContinuousOn (fderiv ℝ g) U) : ContDiffOn ℝ 1 g U := by
  rw [show (1 : ℕ∞ω) = 0 + 1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  exact ⟨fun z hz => (hd z hz).differentiableWithinAt,by simp,contDiffOn_zero.mpr hc⟩
end
end PolarHeat.Riemann
