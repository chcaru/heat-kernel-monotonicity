/-
The endpoint map gives smooth local coordinates at a stationary geodesic.
-/
import PolarHeat.SprayBoundary

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}


def endpoints (U : E × E → C(I,E × E)) (q : E × E) := (q.1,(U q 1).1)

def endpointLinear : (E × E) ≃L[ℝ] (E × E) where
  toFun q := (q.1,q.1 + q.2)
  invFun p := (p.1,p.2 - p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  map_add' := by intro p q; ext <;> simp; abel
  map_smul' := by intro r p; simp [smul_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {U : E × E → C(I,E × E)}

omit [FiniteDimensional ℝ E] in
lemma endpoints_d (h : ContDiffAt ℝ ∞ U z) (v : E × E) :
    fderiv ℝ (endpoints U) z v = (v.1,(fderiv ℝ U z v 1).1) := by
  have hv := (ContinuousMap.evalCLM ℝ (1:I) (M := E × E)).hasFDerivAt.comp z
    (h.differentiableAt (by simp)).hasFDerivAt
  have hh := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk hv.fst
  exact DFunLike.congr_fun hh.fderiv v

omit [FiniteDimensional ℝ E] in
lemma endpoints_smooth (h : ContDiffAt ℝ ∞ U z) : ContDiffAt ℝ ∞ (endpoints U) z :=
  contDiffAt_fst.prodMk ((ContinuousMap.evalCLM ℝ (1:I)
    (M := E × E)).contDiff.contDiffAt.comp z h).fst

namespace GeodesicFamily

variable (H : GeodesicFamily g x U)
include H

omit [FiniteDimensional ℝ E] in
lemma at_rest : endpoints U (x,0) = (x,x) := by rw [endpoints,H.base];rfl

omit [FiniteDimensional ℝ E] in
lemma derivative_at_rest : HasFDerivAt (endpoints U)
    (endpointLinear (E := E) : E × E →L[ℝ] E × E) (x,0) := by
  have hs := H.smooth.self_of_nhds
  have he := ((endpoints_smooth hs).differentiableAt (by simp)).hasFDerivAt
  convert! he using 1
  apply ContinuousLinearMap.ext
  intro v
  rw [endpoints_d hs,H.initial,show ((1:I) : ℝ) = 1 by rfl,one_smul]
  rfl

theorem invert : ∃ L, LocalInverse (endpoints U) L (x,0) :=
  inverse_exists (H.smooth.mono fun _ h => endpoints_smooth h) H.derivative_at_rest

end GeodesicFamily
end
end PolarHeat.Geometry
