/-
The radial phase and the smooth deviation of its Laplacian from half the dimension.
-/
import PolarHeat.SmoothContraction
import PolarHeat.LaplacianProduct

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

def heatPhase (x : E) := (1/4:ℝ) * ⟪x,x⟫

def halfDim (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  (finrank ℝ E : ℝ) / 2

def excess (g : E → Form E) (x : E) := delta g heatPhase x - halfDim E

omit [FiniteDimensional ℝ E] in
lemma heatPhase_smooth : ContDiff ℝ ∞ (heatPhase : E → ℝ) := by
  unfold heatPhase
  exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

omit [FiniteDimensional ℝ E] in
lemma heatPhase_eq (x : E) : heatPhase x = ‖x‖^2 / 4 := by
  rw [heatPhase,real_inner_self_eq_norm_sq];ring

omit [FiniteDimensional ℝ E] in
lemma heatPhase_first (x : E) : fderiv ℝ heatPhase x = (1/2:ℝ) • innerSL ℝ x := by
  ext w
  have he := fixed_line (heatPhase_smooth.differentiable (by simp) x) w
  have hd : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have hh := he.unique ((hd.inner ℝ hd).const_mul (1/4))
  rw [hh]
  simp only [zero_smul,add_zero,_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,
    real_inner_comm x w]
  ring

omit [FiniteDimensional ℝ E] in
lemma heatPhase_second (x v w : E) : second heatPhase x v w = (1/2:ℝ) * ⟪v,w⟫ := by
  rw [second,show fderiv ℝ (heatPhase : E → ℝ) = ((1/2:ℝ) • innerSL ℝ : Form E) from
    funext heatPhase_first,ContinuousLinearMap.fderiv]
  rfl

lemma heatPhase_grad (hp : Positive (g x)) (hg : g x x = innerSL ℝ x) :
    (g x).inverse (fderiv ℝ heatPhase x) = (1/2:ℝ) • x := by
  apply hp.invertible.inverse_apply_eq.mpr
  rw [map_smul,hg,heatPhase_first]

lemma excess_zero (h : g 0 = innerSL ℝ) : excess g 0 = 0 := by
  have hr : Resolves (g 0) (stdOrthonormalBasis ℝ E) := by
    rw [h]
    exact (stdOrthonormalBasis ℝ E).sum_repr'
  have hp : Positive (g 0) := by
    rw [h]
    exact ⟨fun u v => real_inner_comm v u,fun v hv => real_inner_self_pos.mpr hv⟩
  rw [excess,hr.delta hp]
  simp only [hess_apply,heatPhase_second,heatPhase_first,map_zero,smul_zero,gradient,
    _root_.zero_apply,zero_smul,Finset.sum_const_zero,sub_zero,
    real_inner_self_eq_norm_sq,OrthonormalBasis.norm_eq_one,one_pow,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,halfDim]
  ring

lemma excess_smooth (hg : ContDiff ℝ ∞ g) (hp : ∀ x, Positive (g x)) :
    ContDiff ℝ ∞ (excess g) := contDiff_iff_contDiffAt.mpr fun x =>
  (delta_smooth hg.contDiffAt (hp x) heatPhase_smooth.contDiffAt).sub contDiffAt_const
end
end PolarHeat.Geometry
