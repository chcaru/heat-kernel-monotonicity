/-
Differentiate the Gaussian amplitude under a smooth vector field.
-/
import PolarHeat.ErrorForm

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

variable {χ : E → ℝ} {n : ℕ}

variable {U : Set E} {A B F : ℝ → E → ℝ} {j : ℕ} {Z : E → E}

omit [FiniteDimensional ℝ E]
def amplitudeStep (Z : E → E) (A : ℝ → E → ℝ) (t : ℝ) (x : E) :=
  t * fderiv ℝ (A t) x (Z x) - fderiv ℝ heatPhase x (Z x) * A t x

lemma amplitude_smooth (hz : ContDiffAt ℝ ∞ Z x)
    (ha : ContDiffAt ℝ ∞ (Function.uncurry A) (t,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (amplitudeStep Z A)) (t,x) := by
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × E => fderiv ℝ (A p.1) p.2) (t,x) := by
    have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun p : ℝ × E => A p.1)) ((t,x),x) :=
      ha.comp (f := fun p : (ℝ × E) × E => (p.1.1,p.2)) ((t,x),x) ((contDiffAt_fst.comp _
        contDiffAt_fst).prodMk contDiffAt_snd)
    exact hh.fderiv contDiffAt_snd (by simp)
  have hv := hz.comp (f := @Prod.snd ℝ E) (t,x) contDiffAt_snd
  exact (contDiffAt_fst.mul (hd.clm_apply hv)).sub
    ((((heatPhase_smooth.fderiv_right (m := ∞) (by simp)).comp
      contDiff_snd).contDiffAt.clm_apply hv).mul ha)

lemma amplitude_zero (h : ∀ᶠ y in 𝓝 (0:E), ∀ s, A s y = 0) :
    ∀ᶠ y in 𝓝 (0:E), ∀ s, amplitudeStep Z A s y = 0 := by
  filter_upwards [h.eventually_nhds] with y hy s
  have he : A s =ᶠ[𝓝 y] fun _ => 0 := hy.mono fun _ h => h s
  rw [amplitudeStep,he.fderiv_eq,he.self_of_nhds]
  simp

lemma leader_slope (t : ℝ) (x v : E) :
    fderiv ℝ (leader t) x v = leader t x * (-1/t) * fderiv ℝ heatPhase x v := by
  have hf := heatPhase_smooth.differentiable (by simp) x
  have he : DifferentiableAt ℝ (fun y : E => exp ((-1/t) * heatPhase y)) x :=
    (hf.const_mul _).exp
  have hh : leader t = t^(-halfDim E) • (fun y : E => exp ((-1/t) * heatPhase y)) := rfl
  rw [hh,fderiv_const_smul he,first_exp (hf.const_mul _)]
  change (t^(-halfDim E) • (exp ((-1/t)*heatPhase x) •
    fderiv ℝ ((-1/t) • heatPhase) x)) v = _
  rw [fderiv_const_smul hf]
  simp only [Pi.smul_apply,_root_.smul_apply,smul_eq_mul]
  ring
end
end PolarHeat.Geometry
