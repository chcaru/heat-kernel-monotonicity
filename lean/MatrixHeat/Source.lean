/-
Unit mass and the first peak moment give the point source for all
continuous phase tests. No uniform small-time bound is needed.
-/
import MatrixHeat.Spread
import MatrixHeat.Concentrate

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory
open RayCount Laurent Contour Sampling

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem phase_limit (b : Fin n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Vec n → E} (hf : Continuous F)
    (he : ∀ v w : Vec n, (∀ i, zeta (v i) = zeta (w i)) → F v = F w) :
    Tendsto (fun t => ∫ x, law b t x • F (chart b x) ∂cube n) (𝓝[>] 0) (𝓝 (F 0)) := by
  have hd := spread_cont.comp (chart_cont b)
  have hc := hf.comp (chart_cont b)
  refine concentrate isCompact_Icc (cube_ae n) hd (fun _ _ => spread_nonneg _)
    hc (fun _ _ h => he _ _ (spread_zero h)) (fun _ ht => law_nonneg b ht)
    ?_ (fun _ ht => law_mass b ht) (spread_limit b)
  intro s hs
  have hw := law_cont b hs
  exact ⟨cube_int hw,cube_int (hw.mul hd),cube_int (hw.smul hc)⟩

theorem point_source (b : Fin n) : Torus.PointSource b density := by
  intro F hf he
  have hc : Continuous (fun v => conj (F v)) := continuous_star.comp hf
  refine (phase_limit b hc (fun v w h => congrArg conj (he v w h))).congr fun t => ?_
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.real_smul,law,Geometric.sample,Geometric.den,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_mul]
  ring

end
end HeatKernel.FirstFoot.MatrixHeat
