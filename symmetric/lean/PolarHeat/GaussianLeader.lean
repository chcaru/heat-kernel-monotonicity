/-
Space and time derivatives of the Gaussian leader under the radial metric identity.
-/
import PolarHeat.HeatPhase
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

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

def radialRate (t : ℝ) (x : E) := -halfDim E / t + heatPhase x / t^2

def leader (t : ℝ) (x : E) := t^(-halfDim E) * exp ((-1/t) * heatPhase x)

section
omit [FiniteDimensional ℝ E]

lemma leader_eq (t : ℝ) (x : E) :
    leader t x = t^(-halfDim E) * exp (-(‖x‖^2)/(4*t)) := by
  rw [leader,heatPhase_eq]
  congr 2
  ring

lemma leader_pos (ht : 0 < t) (x : E) : 0 < leader t x :=
  mul_pos (rpow_pos_of_pos ht _) (exp_pos _)

lemma leader_space (t : ℝ) : ContDiff ℝ ∞ (leader t : E → ℝ) :=
  contDiff_const.mul (contDiff_const.mul heatPhase_smooth).exp

lemma leader_smooth (ht : 0 < t) (x : E) :
    ContDiffAt ℝ ∞ (Function.uncurry (leader (E := E))) (t,x) :=
  (contDiffAt_fst.rpow contDiffAt_const ht.ne').mul
    (((contDiffAt_const.div contDiffAt_fst ht.ne').mul
      (heatPhase_smooth.contDiffAt.comp _ contDiffAt_snd)).exp)

lemma leader_time (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => leader s x) (leader t x * radialRate t x) t := by
  have ha := Real.hasDerivAt_rpow_const (x := t) (p := -halfDim E) (Or.inl ht.ne')
  have hb := (hasDerivAt_const t (-1:ℝ)).div (hasDerivAt_id' t) ht.ne'
  have hh := ha.mul (hb.mul_const (heatPhase x)).exp
  refine hh.congr_deriv ?_
  simp only [radialRate,leader,Pi.div_apply,rpow_sub_one ht.ne']
  field_simp
  ring

end

lemma phase_energy (hp : Positive (g x)) (hg : g x x = innerSL ℝ x) (a : ℝ) :
    fderiv ℝ (fun y => a * heatPhase y) x
        ((g x).inverse (fderiv ℝ (fun y => a * heatPhase y) x)) =
      a^2 * heatPhase x := by
  have hf := heatPhase_smooth.differentiable (by simp) x
  change fderiv ℝ (a • heatPhase) x ((g x).inverse (fderiv ℝ (a • heatPhase) x)) = _
  rw [fderiv_const_smul hf,map_smul,heatPhase_grad hp hg,heatPhase_first]
  simp only [_root_.smul_apply,smul_eq_mul,map_smul,innerSL_apply_apply,heatPhase]
  ring

lemma phase_cross (hp : Positive (g x)) (hg : g x x = innerSL ℝ x)
    (a : ℝ) (L : E →L[ℝ] ℝ) :
    L ((g x).inverse (fderiv ℝ (fun y => exp (a * heatPhase y)) x)) =
      exp (a * heatPhase x) * a * (1/2) * L x := by
  have hf := heatPhase_smooth.differentiable (by simp) x
  change L ((g x).inverse (fderiv ℝ (fun y => exp ((a • heatPhase) y)) x)) = _
  rw [first_exp (hf.const_smul a),fderiv_const_smul hf,map_smul,map_smul,map_smul,
    heatPhase_grad hp hg]
  simp only [Pi.smul_apply,smul_eq_mul,map_smul]
  ring
end
end PolarHeat.Geometry
