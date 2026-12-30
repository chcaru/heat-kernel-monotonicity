/-
The polar solution in smooth gauge solves the rational heat equation with scalar potential.
-/
import PolarHeat.GaugeSlope
import PolarHeat.StarFlow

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

namespace Gauge

def U (a : Gauge R q) (G : ℝ → V → ℝ) (t : ℝ) (x : V) :=
  a.h x * G t (q+x)

lemma positive (a : Gauge R q) (h : StarFlow R G) (ht : 0 < t) (x : V) :
    0 < a.U G t x := mul_pos (a.pos x) (h.polar.positive _ ht _)

lemma regular (a : Gauge R q) (h : StarFlow R G) (ht : 0 < t) :
    ContDiff ℝ ∞ (a.U G t) :=
  a.reg.mul ((h.regular ht).comp (contDiff_const.add contDiff_id))

lemma smooth (a : Gauge R q) (h : StarFlow R G) (ht : 0 < t) (x : V) :
    ContDiffAt ℝ ∞ (Function.uncurry (a.U G)) (t,x) :=
  (a.reg.comp contDiff_snd).contDiffAt.mul
    ((h.smooth.contDiffAt (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_fst)
    (show (t,q+x) ∈ {z : ℝ × V | 0 < z.1} from ht))).comp (t,x)
      (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd)))

theorem conjugate (a : Gauge R q) :
    ∀ᶠ x in 𝓝 (0:V), Free R q x → ∀ f : V → ℝ, ContDiff ℝ 2 f →
      a.h x * radialOp R f (q+x) = rationalOp R q (fun y => a.h y * f (q+y)) x +
        a.potential x * (a.h x * f (q+x)) := by
  filter_upwards [a.slope_near] with x he hx f hf
  have hr : ContDiff ℝ 2 (fun y => f (q+y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [rational_mul (a.reg.contDiffAt.of_le (by decide)) hr.contDiffAt,he hx,
    radial_translate hf,a.potential_free hx,← mul_assoc _ (a.h x) (f _),
    div_mul_cancel₀ _ (a.pos x).ne']
  ring

theorem equation (a : Gauge R q) (h : StarFlow R G) :
    ∀ᶠ x in 𝓝 (0:V), Free R q x → ∀ t, 0 < t →
      HasDerivAt (fun u => a.U G u x) (rationalOp R q (a.U G t) x +
        a.potential x * a.U G t x) t := by
  filter_upwards [a.conjugate,off_near R q] with x hc hn hx t ht
  rw [U,show a.U G t = (fun y => a.h y * G t (q+y)) from rfl,← hc hx (G t)
    ((h.regular ht).of_le (by decide))]
  exact (h.polar.equation t ht (q+x) (hn hx)).const_mul _
end Gauge
end
end PolarHeat.Stratum
