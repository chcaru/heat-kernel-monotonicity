/-
The full heat equation residual of the finite local expansion, including the radial drift.
-/
import PolarHeat.GaussianLeader
import PolarHeat.TransportCancellation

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

lemma delta_leader (hp : Positive (g x)) (hg : g x x = innerSL ℝ x) (ht : 0 < t)
    (hu : ContDiffAt ℝ 2 u x) :
    delta g (fun y => leader t y * u y) x =
      leader t x * (delta g u x + radialRate t x * u x - transport g 0 u x / t) := by
  have hq : ContDiffAt ℝ 2 heatPhase x := heatPhase_smooth.contDiffAt.of_le (by decide)
  have he : ContDiffAt ℝ 2 (fun y => (-1/t) * heatPhase y) x := contDiffAt_const.mul hq
  have hh (y : E) : leader t y * u y =
      t^(-halfDim E) * (exp ((-1/t) * heatPhase y) * u y) := by rw [leader,mul_assoc]
  simp_rw [hh]
  rw [delta_smul g (he.exp.mul hu),delta_prod hp he.exp hu,delta_exp g he,phase_energy hp hg,
    phase_cross hp hg,delta_smul g hq,leader,radialRate,transport,excess,Nat.cast_zero]
  field_simp
  ring

def kernelSum (g : E → Form E) (n : ℕ) (t : ℝ) (x : E) := leader t x * approx g n t x

theorem Normalized.kernel_equation (h : Normalized g) (n : ℕ)
    (hg : g x x = innerSL ℝ x) (ht : 0 < t) :
    HasDerivAt (fun s => kernelSum g n s x)
      (delta g (kernelSum g n t) x - leader t x * t^n * delta g (coeff g n) x) t := by
  have hh := (leader_time ht x).mul (approx_time g n t x)
  refine hh.congr_deriv ?_
  unfold kernelSum
  rw [delta_leader (h.positive _) hg ht ((h.approx_slice n t).contDiffAt.of_le (by decide))]
  field_simp
  linear_combination (leader t x) * h.residual n t x
end
end PolarHeat.Geometry
