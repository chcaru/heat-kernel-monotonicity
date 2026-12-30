/-
Regular dependence of the cutoff trial on a moving pole, uniformly in space.
-/
import PolarHeat.PatchSupport
import PolarHeat.SmoothForcing
import PolarHeat.FinitePacking

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

abbrev Slab (t : ℝ) (X : Type) := Set.Icc (0:ℝ) t × X

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

variable [FiniteDimensional ℝ E]

def trial (G : E → E → Form E) (F : E → E → X) (r : ℝ) (χ : E → ℝ) (n : ℕ)
    (a : E) := Window.push (F a) (ball 0 r) (Geometry.cutoff (G a) χ n)

def force (G : E → E → Form E) (F : E → E → X) (r : ℝ) (χ : E → ℝ) (n : ℕ)
    (a : E) := Window.push (F a) (ball 0 r) (defectTerm (G a) χ n)

def slab (G : E → E → Form E) (F : E → E → X) (r : ℝ) (χ : E → ℝ) (n : ℕ)
    (t : ℝ) (a : E) (y : Slab t X) :=
  if 0 < (y.1:ℝ) then force G F r χ n a y.1 y.2 else 0

namespace Patch

variable (b : Patch x G F Z r d χ S)
include b

theorem trial_regular (ha : a ∈ S) (y : X) (n m : ℕ) (t : ℝ) :
    Vary.Regular E m (fun p => trial G F r χ n p t) a y := by
  by_cases hy : y ∈ ball x d
  · have hc := (chartAt E x).continuousAt (b.log a ha y hy).2.2
    have hs := Family.truncate b.moving.tensor b.moving.normal b.cutoff.smooth n t
    refine ⟨chartAt E x,_,hc,((hs.comp (contDiff_fst.prodMk b.moving.log)).of_le
      (show (m:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt,?_⟩
    filter_upwards [prod_mem_nhds (b.domain.mem_nhds ha) (isOpen_ball.mem_nhds hy)] with q hq
    exact b.near hq.1 hq.2 (Geometry.cutoff (G q.1) χ n) t
  have hl : d/2 < dist y x :=
    (half_lt_self b.moving.small).trans_le (not_lt.mp hy)
  apply Vary.vanish
  filter_upwards [continuousAt_fst.eventually (b.domain.mem_nhds ha),
    (continuousAt_snd.dist continuousAt_const).eventually (lt_mem_nhds hl)] with q hq hv
  exact (b.far hq hv n t).1
end Patch
end Moving
end
end PolarHeat.Riemann
