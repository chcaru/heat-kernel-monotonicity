/-
Joint smoothness of all the transport coefficients and finite expansions.
-/
import PolarHeat.MovingLaplacian


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Real
namespace Family

variable {g : E → E → Form E} {f : E → E → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (h : ∀ p, Normalized (g p))

include hg h

theorem main_term : ContDiff ℝ ∞ (fun q : E × E => principal (g q.1) q.2) := by
  have he : ContDiff ℝ ∞ (Function.uncurry (fun p => excess (g p))) :=
    (laplace hg h (f := fun _ => heatPhase) (heatPhase_smooth.comp contDiff_snd)).sub
      (contDiff_const (c := halfDim E))
  exact (primitive_smooth he).neg.exp

theorem coefficients (n : ℕ) :
    ContDiff ℝ ∞ (fun q : E × E => coeff (g q.1) n q.2) := by
  have hp := main_term hg h
  induction n with
  | zero => exact hp
  | succ n ih =>
    have hd := laplace hg h (f := fun p => coeff (g p) n) ih
    exact hp.mul (weighted (f := fun p y => delta (g p) (coeff (g p) n) y / principal (g p) y)
      (hd.div hp (fun _ => (principal_pos _ _).ne')) n)

theorem series (n : ℕ) : ContDiff ℝ ∞
    (fun q : ℝ × (E × E) => approx (g q.2.1) n q.1 q.2.2) := by
  induction n with
  | zero => exact (main_term hg h).comp contDiff_snd
  | succ n ih => exact ih.add ((contDiff_fst.pow (n+1)).mul
      ((coefficients hg h (n+1)).comp contDiff_snd))
end Family
end
end PolarHeat.Geometry
