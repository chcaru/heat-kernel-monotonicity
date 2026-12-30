/-
The centered Hessian in the Gaussian average is the Hessian of BF at the contracted point.
-/
import PolarHeat.CovarianceContraction
import PolarHeat.WeightProductBF
import PolarHeat.PrincipalTrace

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

variable {ε : ℝ}
attribute [local instance] formNorm formSpace

def traceBF (R : ι → Factor V) (q z : V) :=
  LinearMap.trace ℝ V ((covariance R q).comp (raised (fderiv ℝ (fderiv ℝ (BF R q)) z)))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma moved_hessian (f : V → ℝ) (q d : V) (ε s : ℝ) :
    hess (fun p => f (spot q d (1-ε) p)) s =
      fderiv ℝ (fderiv ℝ f) ((1-ε) • (q+s • d)) := by
  let x := (1-ε) • (q+s • d)
  have he : fderiv ℝ (fun y => f (x+y)) = fun y => fderiv ℝ f (x+y) :=
    funext fun y => fderiv_comp_add_left x
  change fderiv ℝ (fderiv ℝ (fun y => f (x+y))) 0 = _
  rw [he,fderiv_comp_add_left,add_zero]

namespace LocalData
variable (m : LocalData R G q d) (j : InteriorAt R ((1-ε) • q) G)

omit [MeasurableSpace V] [BorelSpace V] in
theorem BF_principal (he : 0 < ε) (hl : ε < 1)
    (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z)) :
    m.principal j =ᶠ[𝓝 0] fun p => BF R q (spot q d (1-ε) p) := by
  filter_upwards [(site_limit q d ε).eventually (hk.and (weight_amp m.flow m.line he hl)),
    (spot_limit q d (1-ε)).eventually (j.base.and (BF_near R q he hl))] with p hp hj
  have ho : q + site q d ε p = spot q d (1-ε) p := add_sub_cancel ..
  rw [principal,lead,hj.1,hj.2,hp.1,← ho,hp.2]
  simp [site]

end LocalData

end
end PolarHeat.Stratum
