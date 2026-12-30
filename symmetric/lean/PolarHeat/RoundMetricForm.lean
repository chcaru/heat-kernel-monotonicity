/-
The local forms on the quotient from the two scaled spherical speeds.
-/
import PolarHeat.RoundManifold

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Bundle Manifold
open scoped Manifold
namespace Frames
variable (s : Frames E F)

open Geometry Riemann

def metricPart (r : ℝ) (g : Two F → E) (z : Two F) : Form (Two F) :=
  (r^2) • (innerSL ℝ).bilinearComp (fderiv ℝ g z) (fderiv ℝ g z)

lemma metricPart_eq (r : ℝ) (g : Two F → E) (z v w : Two F) :
    metricPart r g z v w = r^2 * ⟪fderiv ℝ g z v,fderiv ℝ g z w⟫ := rfl

lemma smooth_part [FiniteDimensional ℝ F] (r : ℝ) {g : Two F → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (metricPart r g) := by
  have hd := hg.fderiv_right (m := ∞) (by simp)
  rw [← contDiffOn_univ,contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  rw [contDiffOn_univ]
  simp only [metricPart_eq]
  exact contDiff_const.mul
    ((hd.clm_apply contDiff_const).inner ℝ (hd.clm_apply contDiff_const))

def metric (r : ℝ) (a : Pair E) (z : Two F) : Form (Two F) :=
  metricPart r (fun v => (s.pair r a v).1.val) z + metricPart r (fun v => (s.pair r a v).2.val) z

lemma metric_smooth [FiniteDimensional ℝ F] (r : ℝ) (a : Pair E) :
    ContDiff ℝ ∞ (s.metric r a) :=
  (smooth_part r (s.pair_smooth r a).1).add (smooth_part r (s.pair_smooth r a).2)

lemma metric_symm (r : ℝ) (a : Pair E) (z v w : Two F) :
    s.metric r a z v w = s.metric r a z w v := by
  simp only [metric,add_apply,metricPart_eq]
  rw [real_inner_comm,real_inner_comm (fderiv ℝ (fun v => (s.pair r a v).2.val) z v)]
end Frames
end
end PolarHeat.Round
