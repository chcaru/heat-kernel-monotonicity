/-
A common neighborhood of smoothness and the limit of the actual first off-cut derivatives.
-/
import PolarHeat.SmoothFaceCoefficient
import PolarHeat.FaceErrorExplicit
import PolarHeat.FullStratum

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

theorem smooth_formula (h : StarFlow R G) (e : Line R q d) :
    ∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
      Expansion (fun t s => scaledFace R G q d t s / (c * amp R (q+s • d))) (fun _ => 1) b ∧
      (∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ b s) ∧
      Tendsto (fun ε : ℝ => deriv (LocalData.innerCoeff R G q d ε) 0) (𝓝[>] 0)
        (𝓝 (deriv b 0 + ∑ i ∈ walls R q, (R i).m * ⟪(R i).a,q⟫ * mixedLog R q d (R i).a)) := by
  letI := borel V
  letI : BorelSpace V := ⟨rfl⟩
  obtain ⟨m⟩ := localize h e
  obtain ⟨A⟩ := product_germ R q
  obtain ⟨ε,⟨hl,B,k,hk,-⟩,he⟩ := ((m.coefficients A).and self_mem_nhdsWithin).exists
  obtain ⟨c,hc,ha⟩ := hk.remove
  refine ⟨c,m.coefficient A B,hc,ha,m.smooth_coefficient A B he hl,?_⟩
  rw [← mixed_shift]
  simpa only [sub_add_cancel] using! hk.derivative.add_const (shift R q d)

end
end PolarHeat.Stratum
