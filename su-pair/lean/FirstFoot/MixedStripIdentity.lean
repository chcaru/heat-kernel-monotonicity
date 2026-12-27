/-
Uniqueness in an open annulus from real values near a single radius.
-/
import FirstFoot.MixedBounds

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {c a b : ℝ} {f : Coeff}

theorem locally_differentiated
    (hf : ∀ u ∈ Set.Ioo a b, Summable (stretch (u-c) f))
    {z : ℂ} (hz : z ∈ stripSet a b) :
    HasDerivAt (series c f) (series c (D f) z) z := by
  obtain ⟨l,hal,hl⟩ := exists_between hz.1
  obtain ⟨r,hr,hbr⟩ := exists_between hz.2
  have he : z ∈ stripSet l r := ⟨hl,hr⟩
  have hs : Summable fun k => term c f k z :=
    Summable.of_norm_bounded (hf z.re hz).abs fun k => (term_norm z k).le
  have hu := inside_D hal (hl.trans hz.2) hf
  have hv := inside_D (hz.1.trans hr) hbr hf
  exact hasDerivAt_tsum_of_isPreconnected (g := term c f) (g' := term c (D f))
    (hu.abs.add hv.abs) (strip_open l r) (strip_connected l r)
    (fun k w _ => term_deriv c f k w) (fun k _ hw => strip_bound hw k) he hs he

theorem on_strip (hf : ∀ u ∈ Set.Ioo a b, Summable (stretch (u-c) f)) :
    AnalyticOnNhd ℂ (series c f) (stripSet a b) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (locally_differentiated hf hz).differentiableAt.differentiableWithinAt)
    (strip_open _ _)

theorem vertical (hf : ∀ u ∈ Set.Ioo a b, Summable (stretch (u-c) f))
    (hc : c ∈ Set.Ioo a b) (he : ∀ᶠ x : ℝ in 𝓝 c, series c f x = 0) :
    ∀ θ, fourier f θ = 0 := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] c) (𝓝[≠] (c:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Complex.continuous_ofReal.tendsto c).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => hx (Complex.ofReal_injective h)
  have h0 : (c:ℂ) ∈ stripSet a b := hc
  have hn : ∃ᶠ z in 𝓝[≠] (c:ℂ), series c f z = 0 :=
    ht.frequently (he.filter_mono nhdsWithin_le_nhds).frequently
  have hh : Set.EqOn (series c f) (fun _ => 0) (stripSet a b) :=
    (on_strip hf).eqOn_of_preconnected_of_frequently_eq (fun _ _ => analyticAt_const)
      (strip_connected _ _) h0 hn
  intro θ
  have hx : pt c θ ∈ stripSet a b := by simp [stripSet,pt,hc]
  have hs : stretch 0 f = f := by funext j; simp [stretch]
  have hu := hh hx
  rwa [Contour.expand,sub_self,hs] at hu

end Mixed

end
end HeatKernel.FirstFoot
