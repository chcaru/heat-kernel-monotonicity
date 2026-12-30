/-
The unscaled expansion on a fixed open segment with a common time cutoff and constants.
-/
import PolarHeat.UnscaledFace
import PolarHeat.FaceFactorization

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

open MeasureTheory
variable [FiniteDimensional ℝ V] {ε : ℝ}

theorem display (h : StarFlow R G) (e : Line R q d) :
    ∃ (c C δ τ : ℝ) (b : ℝ → ℝ) (H : ℝ → ℝ → ℝ), 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < τ ∧
      (∀ s : ℝ, |s| < δ → ContDiffAt ℝ ∞ b s ∧ ∀ t ∈ Set.Ioo (0:ℝ) τ,
        G t (q+s • d) = c * t^(-(order R q)) * exp (-‖q+s • d‖^2/(4*t)) *
          faceAmp R q (q+s • d) * (1 + t*b s + H t s) ∧
        ContDiffAt ℝ 1 (H t) s ∧ |H t s| ≤ C*t^2 ∧ |deriv (H t) s| ≤ C*t^2) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (fun s : ℝ => correction R G
        ((1-ε) • (q+s • d))) 0) ∧
      Tendsto (fun ε : ℝ => deriv (fun s : ℝ => correction R G ((1-ε) • (q+s • d))) 0)
        (𝓝[>] 0) (𝓝 (deriv b 0 + ∑ i ∈ walls R q, (R i).m * ⟪(R i).a,q⟫ * mixedLog R q d (R i).a)) := by
  obtain ⟨c,b,hc,he,hb,hl⟩ := smooth_formula h e
  obtain ⟨C,hC,hE⟩ := he.actual
  obtain ⟨P,hP,U,hU,hbnd⟩ := eventually_prod_iff.mp hE
  obtain ⟨δ,hδ,hg⟩ := Metric.eventually_nhds_iff.mp (hb.and (hU.and e.face_amp))
  obtain ⟨τ,hτ,hT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
  refine ⟨c,C,δ,τ,b,remainder R G q d c b,hc,hC,hδ,hτ,?_,?_,hl⟩
  · intro s hs
    obtain ⟨hsb,hsU,hsa⟩ := hg (y := s) (by simpa [Real.dist_eq] using hs)
    refine ⟨hsb,fun t ht => ⟨?_,(hbnd (hT ht) hsU).2⟩⟩
    have eq := unscale R G q d hc b ht.1 s
    rw [pulse_display,hsa,← mul_assoc] at eq
    exact eq
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact (e.inner_smooth h hε.1 hε.2).self_of_nhds.differentiableAt (by simp)

end
end PolarHeat.Stratum
