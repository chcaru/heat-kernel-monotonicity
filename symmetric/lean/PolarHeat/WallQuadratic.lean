/-
The quadratic moment of a product, including the mixed wall term.
-/
import PolarHeat.DilatedHessian

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

variable {ε r : ℝ} (B : WallGerm R q ε)
attribute [local instance] formNorm formSpace

def quad (R : ι → Factor V) (q : V) (f : V → ℝ) (x : V) :=
  moment2 R q (fderiv ℝ (fderiv ℝ f) x)

lemma quad_smooth (R : ι → Factor V) (q : V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (quad R q f) :=
  (moment2 R q).contDiff.comp ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))

lemma moment_congr (R : ι → Factor V) (q : V) {T U : Form V} (he : ∀ v, T v v = U v v) :
    moment2 R q T = moment2 R q U := by
  simp only [moment2_eq,he]

theorem quad_weight (h : StarFlow R G) (hf : ContDiff ℝ ∞ f) (x : V) (c r : ℝ) :
    quad R q (fun y => c * B.val y * dilated f x r y) 0 =
    c * (r^2 * quad R q f x + f x * quad R q B.val 0 -
      r/ε * (2 * μ0 R q * fderiv ℝ f x (wallVector R q))) := by
  let T : Form V := c • (r^2 • fderiv ℝ (fderiv ℝ f) x +
    f x • fderiv ℝ (fderiv ℝ B.val) 0 - (r/ε) • cross (wallVector R q) (fderiv ℝ f x))
  refine Eq.trans (b := moment2 R q T) (moment_congr R q ?_) ?_
  · intro v
    simpa only [T,second,_root_.smul_apply,add_apply,sub_apply,smul_eq_mul] using!
      second_weight B hf x v c r
  simp only [T,map_smul,map_add,map_sub,smul_eq_mul,quad,wall_moment h]
end
end PolarHeat.Stratum
