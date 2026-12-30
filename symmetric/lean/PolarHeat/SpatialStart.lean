/-
Finite dimensional directional limits and spatial derivatives of a smooth family.
-/
import PolarHeat.PulseDecay

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

open Module

lemma start_op [FiniteDimensional ℝ D] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℝ × D → D →L[ℝ] Y}
    (h : ∀ v, ∃ l : Y, Tendsto (fun p => A p v) (startFilter D) (𝓝 l)) :
    ∃ L, Tendsto A (startFilter D) (𝓝 L) := by
  let e : (D →L[ℝ] Y) ≃L[ℝ] Fin (finrank ℝ D) → Y :=
    ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm).arrowCongr
      (1 : Y ≃L[ℝ] Y)).trans (ContinuousLinearEquiv.piRing _)
  have he (i : Fin (finrank ℝ D)) :
      ∃ l, Tendsto (fun p => e (A p) i) (startFilter D) (𝓝 l) := h _
  choose l hl using he
  have hh : Tendsto (fun p => e (A p)) (startFilter D) (𝓝 l) := tendsto_pi_nhds.mpr hl
  exact ⟨e.symm l,by simpa [Function.comp_def] using! (e.symm.continuous.tendsto l).comp hh⟩

lemma spatial_smooth (h : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun p : ℝ × D => fderiv ℝ (F p.1) p.2) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × D => F p.1)) :=
    h.comp (f := fun p : (ℝ × D) × D => (p.1.1,p.2))
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hh.fderiv contDiff_snd (by simp)

lemma spatial_first (h : ContDiff ℝ ∞ (Function.uncurry F)) (v : D) :
    ContDiff ℝ ∞ (Function.uncurry fun t y => fderiv ℝ (F t) y v) :=
  (spatial_smooth h).clm_apply contDiff_const

lemma spatial_second (h : ContDiff ℝ ∞ (Function.uncurry F)) (u v : D) :
    ContDiff ℝ ∞ (Function.uncurry fun t y => second (F t) y u v) := by
  have he (s : ℝ) (y : D) :
      second (F s) y u v = fderiv ℝ (fun z => fderiv ℝ (F s) z v) y u := by
    exact (fixed_twice ((amplitude_slice h.contDiffAt).of_le (by decide)) u v).unique
      (fixed_line ((amplitude_slice (spatial_first h v).contDiffAt).differentiableAt
        (by simp)) u)
  simp_rw [he]
  exact spatial_first (spatial_first h v) u
end
end PolarHeat.Riemann
