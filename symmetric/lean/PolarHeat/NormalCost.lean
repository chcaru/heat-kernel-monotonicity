/-
The action of the geodesic joining two nearby points and the eikonal bound on its derivative.
-/
import PolarHeat.NormalChart

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace Normal

variable {U : E × E → C(I,E × E)} {L : E × E → E × E} (H : Normal g x U L)
include H


omit [FiniteDimensional ℝ E] in
lemma cost_smooth : ∀ᶠ p in 𝓝 (x,x), ContDiffAt ℝ ∞ (cost g L) p := by
  filter_upwards [H.small.eventually H.family.regular,H.smooth,
    H.small.eventually H.family.paths] with p hr hl hp
  have h := hr 0
  rw [hp.1] at h
  exact (energy_smooth h.1).comp p hl

theorem cost_deriv :
    ∀ᶠ p in 𝓝 (x,x), ∀ w : E × E,
      fderiv ℝ (cost g L) p w = momentum g (U (L p) 1) w.2 - momentum g (L p) w.1 := by
  filter_upwards [H.small.eventually H.family.regular,H.smooth,H.variation,
    H.small.eventually H.family.paths,H.small.eventually H.family.boundary]
    with p hr hl hv hp hb w
  have h := hr 0
  rw [hp.1] at h
  have hd := ((energy_smooth (z := L p) h.1).differentiableAt (by simp)).hasFDerivAt.comp p
    (hl.differentiableAt (by simp)).hasFDerivAt
  rw [cost,hd.fderiv,ContinuousLinearMap.comp_apply]
  have he := hb (fderiv ℝ L p w) 1
  have hw₁ : (fderiv ℝ L p w).1 = w.1 := by
    have hw := congrArg Prod.fst (hv w)
    exact hw
  have hw₂ : (fderiv ℝ U (L p) (fderiv ℝ L p w) 1).1 = w.2 := congrArg Prod.snd (hv w)
  rw [hw₁,hw₂,show ((1:I):ℝ) = 1 by rfl,one_mul] at he
  rw [he,add_sub_cancel_left]

theorem eikonal_bound : ∀ᶠ p in 𝓝 (x,x), 0 ≤ cost g L p ∧
    ∀ v : E, (fderiv ℝ (cost g L) p (0,v)) ^ 2 ≤ 2 * cost g L p * g p.2 v v := by
  filter_upwards [H.cost_deriv,H.endpoints_eq,H.small.eventually H.family.speed,
    H.small.eventually H.family.regular] with p hd he hs hp
  have ht : (U (L p) 1).1 = p.2 := congrArg Prod.snd he
  have hh : 2 * cost g L p = g (U (L p) 1).1 (U (L p) 1).2 (U (L p) 1).2 := by
    rw [cost,Function.comp_apply,← hs 1,energy,momentum];ring
  refine ⟨by linarith [(hp 1).2.nonneg (U (L p) 1).2],fun v => ?_⟩
  rw [hd,hh]
  simp only [map_zero,sub_zero]
  rw [← ht]
  exact (hp 1).2.cauchy _ _

end Normal
end
end PolarHeat.Geometry
