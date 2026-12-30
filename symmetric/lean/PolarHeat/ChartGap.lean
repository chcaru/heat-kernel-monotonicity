/-
Near a diagonal triple the full hinged energy gap is smooth in all variables.
-/
import PolarHeat.QuadraticUniform
import PolarHeat.Hinged

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric Bridge
variable {a b y : X}

def chartGap (x : X) (p : E × E × E) :=
  gap ((chartAt E x).symm p.1) ((chartAt E x).symm p.2.1) ((chartAt E x).symm p.2.2)

theorem gap_smooth (x : X) :
    ∀ᶠ p in 𝓝 (chartAt E x x,chartAt E x x,chartAt E x x), ContDiffAt ℝ ∞ (chartGap x) p := by
  have he : chartGap (E := E) x = fun p : E × E × E =>
      2 * halfSquare x (p.1,p.2.2) + 2 * halfSquare x (p.2.2,p.2.1) -
      halfSquare x (p.1,p.2.1) := by
    funext p
    unfold chartGap gap Bridge.energy halfSquare
    ring
  rw [he]
  have h := halfSquare_smooth (E := E) x
  let f := fun p : E × E × E => (p.1,p.2.2)
  let g := fun p : E × E × E => (p.2.2,p.2.1)
  let q := fun p : E × E × E => (p.1,p.2.1)
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd)
  have hq : ContDiff ℝ ∞ q := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  filter_upwards [hf.continuous.continuousAt.eventually h,hg.continuous.continuousAt.eventually h,
    hq.continuous.continuousAt.eventually h] with p h₁ h₂ h₃
  exact ((contDiffAt_const.mul (h₁.comp p hf.contDiffAt)).add
    (contDiffAt_const.mul (h₂.comp p hg.contDiffAt))).sub (h₃.comp p hq.contDiffAt)
end
end PolarHeat.Riemann
