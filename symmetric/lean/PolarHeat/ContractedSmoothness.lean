/-
The first off-cut coefficient is smooth at every point of a short contracted face interval.
-/
import PolarHeat.FaceDerivativeLimit
import PolarHeat.FaceMixedDerivative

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

theorem Line.inner_smooth (e : Line R q d) (h : StarFlow R G) (hp : 0 < ε) (hl : ε < 1) :
    ∀ᶠ u in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (LocalData.innerCoeff R G q d ε) u := by
  have hb := e.interior (sub_pos.mpr hl) (sub_lt_self _ hp)
  have hf : ∀ᶠ u : ℝ in 𝓝 0, ClassicalType.Star R ((1-ε) • (q+u • d)) := by
    unfold ClassicalType.Star
    rw [eventually_all]
    intro i
    refine (show Continuous (fun u : ℝ => |⟪(R i).a,(1-ε) • (q+u • d)⟫|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds ?_)
    simpa using hb i
  filter_upwards [hf] with u hu
  obtain ⟨a⟩ := h.interior _ hu
  exact a.smooth_correction.comp u (show ContDiffAt ℝ ∞
    (fun u : ℝ => (1-ε) • (q+u • d)) u by fun_prop)

end
end PolarHeat.Stratum
