/-
Exact cancellation at every lower order in the truncated heat parametrix.
-/
import PolarHeat.HeatCoefficients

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

namespace Normalized
variable (h : Normalized g)
include h

lemma advance_transport (n : ℕ) (t : ℝ) (x : E) :
    transport g 0 (approx g (n+1) t) x + t * velocity g (n+1) t x =
      transport g 0 (approx g n t) x + t * velocity g n t x +
        t^(n+1) * delta g (coeff g n) x := by
  have ha := (h.approx_slice n t).differentiable (by simp) x
  have hc := (h.coeff_smooth (n+1)).differentiable (by simp) x
  have hd := ha.hasFDerivAt.add (hc.hasFDerivAt.const_smul (t^(n+1)))
  rw [← h.recurrence]
  unfold transport
  rw [approx,velocity]
  have he : fderiv ℝ (fun x => approx g n t x + t^(n+1) * coeff g (n+1) x) x =
      fderiv ℝ (approx g n t) x + t^(n+1) • fderiv ℝ (coeff g (n+1)) x := hd.fderiv
  rw [he,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  push_cast
  ring

lemma advance_delta (n : ℕ) (t : ℝ) (x : E) :
    delta g (approx g (n+1) t) x =
      delta g (approx g n t) x + t^(n+1) * delta g (coeff g (n+1)) x := by
  have ha := ((h.approx_slice n t).of_le (show (2:ℕ∞ω) ≤ ∞ by decide)).contDiffAt (x := x)
  have hc := ((h.coeff_smooth (n+1)).of_le (show (2:ℕ∞ω) ≤ ∞ by decide)).contDiffAt (x := x)
  rw [approx,delta_add g ha (contDiffAt_const.mul hc),delta_smul g hc]

theorem residual (n : ℕ) (t : ℝ) (x : E) :
    transport g 0 (approx g n t) x + t * velocity g n t x =
      t * delta g (approx g n t) x - t^(n+1) * delta g (coeff g n) x := by
  induction n with
  | zero =>
    rw [approx,velocity,h.principal_equation,coeff]
    ring
  | succ n ih =>
    rw [h.advance_transport,h.advance_delta,ih]
    ring

end Normalized
end
end PolarHeat.Geometry
