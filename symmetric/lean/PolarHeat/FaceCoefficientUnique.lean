/-
Both the leading constant and the first coefficient germ are uniquely determined by the heat kernel on the line.
-/
import PolarHeat.FaceTransportIntegral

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

omit [FiniteDimensional ℝ V] in
theorem unique_expansion {c c' : ℝ} {b' : ℝ → ℝ}
    (hc : 0 < c) (hc' : 0 < c')
    (e : Expansion (fun t s => scaledFace R G q d t s / (c * amp R (q+s • d))) (fun _ => 1) b)
    (e' : Expansion (fun t s => scaledFace R G q d t s / (c' * amp R (q+s • d))) (fun _ => 1) b') :
    c = c' ∧ b =ᶠ[𝓝 0] b' := by
  have hp : 0 < amp R q := exp_pos _
  have he : Tendsto (fun t => scaledFace R G q d t 0) (𝓝[>] 0) (𝓝 (c * amp R q)) := by
    simpa only [zero_smul,add_zero,one_mul,div_mul_cancel₀ _ (mul_pos hc hp).ne'] using!
      e.value.mul_const (c*amp R q)
  have he' : Tendsto (fun t => scaledFace R G q d t 0) (𝓝[>] 0) (𝓝 (c' * amp R q)) := by
    simpa only [zero_smul,add_zero,one_mul,div_mul_cancel₀ _ (mul_pos hc' hp).ne'] using!
      e'.value.mul_const (c'*amp R q)
  have hh := mul_right_cancel₀ hp.ne' (tendsto_nhds_unique he he')
  subst c'
  refine ⟨rfl,?_⟩
  filter_upwards [e.at_zero,e'.at_zero] with s hs hs'
  exact tendsto_nhds_unique hs.1 hs'.1

end
end PolarHeat.Stratum
