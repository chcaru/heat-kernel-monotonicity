/-
Finite-dimensionality upgrades convergence on each pair of directions to operator norm convergence.
-/
import PolarHeat.SpatialJetLimits

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace Spatial

lemma near_op [FiniteDimensional ℝ V] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℝ × V → V →L[ℝ] Y}
    (h : ∀ v, ∃ l : Y, Tendsto (fun p => A p v) (atStart x) (𝓝 l)) :
    ∃ L, Tendsto A (atStart x) (𝓝 L) := by
  let e : (V →L[ℝ] Y) ≃L[ℝ] Fin (finrank ℝ V) → Y :=
    ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm).arrowCongr
      (1 : Y ≃L[ℝ] Y)).trans (ContinuousLinearEquiv.piRing _)
  have he (i : Fin (finrank ℝ V)) :
      ∃ l, Tendsto (fun p => e (A p) i) (atStart x) (𝓝 l) := h _
  choose l hl using he
  have hh : Tendsto (fun p => e (A p)) (atStart x) (𝓝 l) := tendsto_pi_nhds.mpr hl
  exact ⟨e.symm l,by simpa [Function.comp_def] using! (e.symm.continuous.tendsto l).comp hh⟩

variable [FiniteDimensional ℝ V] (h : Limit x G g)
include h

lemma Limit.gradient :
    ∃ L, Tendsto (fun p : ℝ × V => fderiv ℝ (G p.1) p.2) (atStart x) (𝓝 L) :=
  near_op fun v => ⟨_,h.first v⟩

lemma Limit.hessian :
    ∃ L, Tendsto (fun p : ℝ × V => fderiv ℝ (fderiv ℝ (G p.1)) p.2) (atStart x) (𝓝 L) :=
  near_op fun u => near_op fun v => ⟨_,h.mixed u v⟩

end Spatial
end
end PolarHeat.Riemann
