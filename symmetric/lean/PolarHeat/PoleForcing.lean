/-
The pole derivative of the defect has two smooth amplitudes and loses one power of time.
-/
import PolarHeat.PoleGaussian

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real
namespace Pole
variable {Z : E × E → E} {A B : ℝ × E × E → ℝ}
    {w a v : E} {t : ℝ} {n : ℕ}

theorem shifted (hz : ContDiff ℝ ∞ Z) (ha : ContDiff ℝ ∞ A)
    (w a v : E) (ht : 0 < t) :
    fderiv ℝ (fun p => leader t (Z (p,w)) * A (t,p,w)) a v =
      leader t (Z (a,w)) / t * shift Z v A (t,a,w) := by
  rw [product hz ha,shift]
  field_simp

set_option maxHeartbeats 400000 in
theorem combined (hz : ContDiff ℝ ∞ Z) (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (w a v : E) (ht : 0 < t) (n : ℕ) :
    fderiv ℝ (fun p => t⁻¹ * (leader t (Z (p,w)) * A (t,p,w)) +
      t^n * (leader t (Z (p,w)) * B (t,p,w))) a v =
      leader t (Z (a,w)) / t^2 * (shift Z v A (t,a,w) +
        t^(n+1) * shift Z v B (t,a,w)) := by
  have hh : DifferentiableAt ℝ (fun p => leader t (Z (p,w))) a :=
    ((leader_space t).comp (hz.comp (contDiff_id.prodMk contDiff_const))).differentiable
      (by simp) a
  have hu := hh.fun_mul (slice ha t w a)
  have hg := hh.fun_mul (slice hb t w a)
  rw [fderiv_fun_add (hu.const_mul _) (hg.const_mul _),
    fderiv_const_mul hu,fderiv_const_mul hg]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rw [shifted hz ha _ _ _ ht,shifted hz hb _ _ _ ht,pow_succ]
  field_simp
  ring

end Pole
end
end PolarHeat.Geometry
