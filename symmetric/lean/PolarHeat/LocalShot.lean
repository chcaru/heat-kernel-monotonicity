/-
The vertical differential of the endpoint in moving orthonormal coordinates.
-/
import PolarHeat.LocalGauss
import PolarHeat.NormalStationary


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {U : E × E → C(I,E × E)} {L : E × E → E × E} {A : E → E →L[ℝ] E}

namespace Shot

def frame (g : E → Form E) (x : E) (A : E → E →L[ℝ] E) :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y ∧ ∀ u v, g y (A y u) (A y v) = ⟪u,v⟫

variable (H : Normal g x U L) (B : frame g x A)

def data (A : E → E →L[ℝ] E) (q : E × E) := (q.1, A q.1 q.2)
def arrival (A : E → E →L[ℝ] E) (U : E × E → C(I,E × E)) (q : E × E) := (U (data A q) 1).1

include B

omit [FiniteDimensional ℝ E] in
theorem small : Tendsto (data A) (𝓝 (x,0)) (𝓝 (x,0)) := by
  have h := continuousAt_fst.prodMk
    ((B.self_of_nhds.1.continuousAt.comp (continuousAt_fst (p := (x,(0:E))))).clm_apply
      continuousAt_snd)
  simp only [ContinuousAt,Function.comp_apply,map_zero] at h
  exact h

include H

omit [FiniteDimensional ℝ E] in
theorem regular : ∀ᶠ q in 𝓝 (x,(0:E)), ContDiffAt ℝ ∞ (arrival A U) q := by
  filter_upwards [(small B).eventually H.family.smooth,continuousAt_fst.eventually B] with q h hb
  exact ((endpoints_smooth h).comp q
    (contDiffAt_fst.prodMk ((hb.1.comp q contDiffAt_fst).clm_apply contDiffAt_snd))).snd

omit B in
theorem base : ∀ᶠ p in 𝓝 x, arrival A U (p,0) = p := by
  filter_upwards [H.family.stationary] with p hp
  rw [arrival,data,map_zero,hp]
  rfl

omit [FiniteDimensional ℝ E] in
theorem vertical :
    ∀ᶠ q in 𝓝 (x,(0:E)), ∀ w, fderiv ℝ (arrival A U) q (0,w) =
      (fderiv ℝ U (data A q) (0,A q.1 w) 1).1 := by
  filter_upwards [(small B).eventually H.family.smooth,continuousAt_fst.eventually B]
    with q hu hb w
  have hd := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt (x := q)
  have he := hd.prodMk ((((hb.1.differentiableAt (by simp)).hasFDerivAt.comp q hd)).clm_apply
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt)
  have hh := (((endpoints_smooth hu).differentiableAt (by simp)).hasFDerivAt.comp q he).snd
  have hi := DFunLike.congr_fun hh.fderiv ((0:E),w)
  simp only [ContinuousLinearMap.comp_apply,endpoints_d hu] at hi
  exact hi.trans (by simp [data])
end Shot
end
end PolarHeat.Geometry
