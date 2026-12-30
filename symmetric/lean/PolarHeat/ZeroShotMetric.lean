/-
The radial identity normalizes the tensor at each center and makes the joint endpoint map regular.
-/
import PolarHeat.ShotMetric


open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {U : E × E → C(I,E × E)} {L : E × E → E × E} {A : E → E →L[ℝ] E}

namespace Shot

variable {P : E × E → E} {G : E × E → Form E}

omit [FiniteDimensional ℝ E] in
theorem radial_zero (hd : ∀ᶠ q in 𝓝 (x,(0:E)), ContDiffAt ℝ ∞ G q)
    (hr : ∀ᶠ q in 𝓝 (x,(0:E)), G q q.2 = innerSL ℝ q.2) :
    ∀ᶠ p in 𝓝 x, G (p,0) = innerSL ℝ := by
  have h : Tendsto (fun p => (p,(0:E))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.eventually hd,h.eventually hr.eventually_nhds] with p hp he
  have hh := ((hp.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt)
  have ht := (innerSL ℝ (E := E)).hasFDerivAt.comp (p,0)
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have ha := hh.unique (ht.congr_of_eventuallyEq he)
  ext v w
  have hv := DFunLike.congr_fun ha ((0:E),v)
  simpa using DFunLike.congr_fun hv w

omit [FiniteDimensional ℝ E] in
theorem injective_pair (he : pull g P (x,0) = innerSL ℝ)
    (hp : ContDiffAt ℝ ∞ P (x,0)) :
    Function.Injective (fderiv ℝ (fun q : E × E => (q.1,P q)) (x,0)) := by
  erw [((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk
    (hp.differentiableAt (by simp)).hasFDerivAt).fderiv]
  intro a b h
  apply sub_eq_zero.mp
  have hv := (map_sub ((ContinuousLinearMap.fst ℝ E E).prod (fderiv ℝ P (x,0))) a b).trans
    (sub_eq_zero.mpr h)
  generalize a - b = q at hv ⊢
  obtain ⟨u,v⟩ := q
  have hu : u = 0 := congrArg Prod.fst hv
  subst u
  have hd : fderiv ℝ P (x,0) (0,v) = 0 := congrArg Prod.snd hv
  have h := DFunLike.congr_fun (DFunLike.congr_fun he v) v
  rw [pull_eq,hd,map_zero,innerSL_apply_apply] at h
  exact Prod.ext rfl (inner_self_eq_zero.mp h.symm)
end Shot
end
end PolarHeat.Geometry
