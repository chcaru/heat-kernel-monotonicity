/-
Derivative of the entire face coefficient at each contraction, before taking the limit.
-/
import PolarHeat.UniqueFace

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

variable {ε r : ℝ} (A : ProductGerm R q) (B : WallGerm R q ε)
attribute [local instance] formNorm formSpace

namespace LocalData
variable (m : LocalData R G q d) (j : InteriorAt R ((1-ε) • q) G)

omit [MeasurableSpace V] [BorelSpace V] in
lemma motion_smooth : ContDiff ℝ ∞ m.motion := by
  have he : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2,center q d p.1 p.2)) := by
    simp only [center_eq]
    fun_prop
  exact (m.a.transport m.flow.central m.flow.weyl m.line).1.smooth.comp he

def velocity (ε : ℝ) := D (0,1) m.motion (ε,0)

omit [MeasurableSpace V] [BorelSpace V] in
lemma velocity_cont : Continuous m.velocity :=
  (smoothD m.motion_smooth (0,1)).continuous.comp (continuous_id.prodMk continuous_const)

omit [MeasurableSpace V] [BorelSpace V] in
lemma motion_deriv (ε : ℝ) :
    HasDerivAt (fun s => m.motion (ε,s)) (m.velocity ε) 0 := by
  simpa [velocity,Prod.smul_mk,Prod.mk_add_mk] using! at_zero m.motion_smooth (ε,0) (0,1)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
include j in
lemma inner_deriv :
    DifferentiableAt ℝ (innerCoeff R G q d ε) 0 := by
  have hh : DifferentiableAt ℝ (fun s : ℝ => (1-ε) • (q+s • d)) 0 := by fun_prop
  exact (DifferentiableAt.comp _ (by simpa using j.smooth_correction.differentiableAt (by simp)) hh : DifferentiableAt ℝ (Riemann.correction R G ∘ _) _)

include j in
theorem coefficient_deriv :
    deriv (m.coefficient A B) 0 =
      (1-ε) * deriv (innerCoeff R G q d ε) 0 + ε * m.velocity ε +
        ε/(1-ε) * deriv (A.ratio d) 0 - shift R q d := by
  have hh := ((A.ratio_smooth m.flow d).differentiable (by simp) 0).hasDerivAt
  exact ((((((inner_deriv (d := d) j).hasDerivAt.const_mul (1-ε)).fun_add
    ((m.motion_deriv ε).const_mul ε)).fun_add (hh.const_mul (ε/(1-ε)))).add_const
    (ε*(1-ε)/(2 * μ0 R q) * quad R q B.val 0)).fun_sub (A.drift_deriv d)).deriv
end LocalData
end
end PolarHeat.Stratum
