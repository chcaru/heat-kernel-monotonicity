/-
Split the residual exactly into a smooth cutoff derivative term and the final transport error.
-/
import PolarHeat.ParametrixEquation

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

lemma leader_cross (hp : Positive (g x)) (hg : g x x = innerSL ℝ x)
    (t : ℝ) (L : E →L[ℝ] ℝ) :
    L ((g x).inverse (fderiv ℝ (leader t) x)) = leader t x * (-1/t) * (1/2) * L x := by
  let a := -1/t
  have he : DifferentiableAt ℝ (fun y : E => exp (a * heatPhase y)) x :=
    ((heatPhase_smooth.differentiable (by simp) x).const_mul a).exp
  have hh : leader t = t^(-halfDim E) • (fun y : E => exp ((-1/t) * heatPhase y)) := rfl
  dsimp [a] at he
  rw [hh,fderiv_const_smul he,map_smul,map_smul,phase_cross hp hg,smul_eq_mul]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

lemma kernel_cross (h : Normalized g) (hg : g x x = innerSL ℝ x)
    (n : ℕ) (t : ℝ) (L : E →L[ℝ] ℝ) :
    fderiv ℝ (kernelSum g n t) x ((g x).inverse L) = leader t x *
      (fderiv ℝ (approx g n t) x ((g x).inverse L) - (approx g n t x * L x)/(2*t)) := by
  unfold kernelSum
  rw [fixed_mul ((leader_space t).differentiable (by simp) x)
    ((h.approx_slice n t).differentiable (by simp) x),
    (h.positive _).dual_symm L (fderiv ℝ (leader t) x),leader_cross (h.positive _) hg]
  ring

def fringe (g : E → Form E) (χ : E → ℝ) (n : ℕ) (t : ℝ) (x : E) :=
  approx g n t x * fderiv ℝ χ x x -
    t * (approx g n t x * delta g χ x +
      2 * fderiv ℝ (approx g n t) x ((g x).inverse (fderiv ℝ χ x)))

def cutoff (g : E → Form E) (χ : E → ℝ) (n : ℕ) (t : ℝ) (x : E) :=
  χ x * kernelSum g n t x

def defectTerm (g : E → Form E) (χ : E → ℝ) (n : ℕ) (t : ℝ) (x : E) :=
  leader t x * (fringe g χ n t x / t - t^n * χ x * delta g (coeff g n) x)

theorem Normalized.cutoff_equation (h : Normalized g) (hc : ContDiff ℝ ∞ χ)
    (n : ℕ) (hg : g x x = innerSL ℝ x) (ht : 0 < t) :
    HasDerivAt (fun s => cutoff g χ n s x)
      (delta g (cutoff g χ n t) x + defectTerm g χ n t x) t := by
  have hu : ContDiffAt ℝ 2 (kernelSum g n t) x :=
    ((leader_space t).mul (h.approx_slice n t)).contDiffAt.of_le (by decide)
  refine ((h.kernel_equation n hg ht).const_mul (χ x)).congr_deriv ?_
  unfold cutoff
  rw [delta_prod (h.positive _) (hc.contDiffAt.of_le (by decide)) hu,kernel_cross h hg]
  unfold defectTerm fringe
  rw [show kernelSum g n t x = leader t x * approx g n t x from rfl]
  field_simp
  ring
end
end PolarHeat.Geometry
