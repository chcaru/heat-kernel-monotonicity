/-
Uniform local inversion around a compact set on which the map is injective.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


variable {f : V → V} {K : Set V}

theorem regular_inverse {x : V} (hf : ContDiffAt ℝ ∞ f x)
    (hu : IsUnit (fderiv ℝ f x)) :
    ∃ g : V → V, ContDiffAt ℝ ∞ g (f x) ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ (∀ᶠ y in 𝓝 (f x), f (g y) = y) := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨u,hu⟩ := hu
  have hd : HasFDerivAt f (ContinuousLinearEquiv.ofUnit u : V →L[ℝ] V) x := by
    change HasFDerivAt f u.val x
    rw [hu]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hs := hf.hasStrictFDerivAt' hd (by simp)
  exact ⟨_,hf.to_localInverse hd (by simp),hs.eventually_left_inverse,hs.eventually_right_inverse⟩

theorem injective_open (hK : IsCompact K) (hi : InjOn f K)
    (hr : ∀ x ∈ K, ContDiffAt ℝ ∞ f x ∧ IsUnit (fderiv ℝ f x)) :
    ∃ U : Set V, IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  let S := {z : V × V | f z.1 = f z.2 → z.1 = z.2}
  have sub : K ×ˢ K ⊆ interior S := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases e : x = y
    · subst y
      obtain ⟨g,_,hl,_⟩ := regular_inverse (hr x hx).1 (hr x hx).2
      change ∀ᶠ z : V × V in 𝓝 (x,x), f z.1 = f z.2 → z.1 = z.2
      filter_upwards [continuousAt_fst.tendsto.eventually hl,
        continuousAt_snd.tendsto.eventually hl] with z hz hw he
      exact hz.symm.trans ((congrArg g he).trans hw)
    have hc : ContinuousAt (fun z : V × V => f z.1 - f z.2) (x,y) :=
      ((hr x hx).1.continuousAt.comp continuousAt_fst).sub
        ((hr y hy).1.continuousAt.comp continuousAt_snd)
    have hed : f x - f y ≠ 0 := sub_ne_zero.mpr (fun h => e (hi hx hy h))
    filter_upwards [hc.eventually_ne hed] with z hz
    exact fun h => (hz (sub_eq_zero.mpr h)).elim
  obtain ⟨U,W,hu,hw,ku,kw,huw⟩ := generalized_tube_lemma hK hK isOpen_interior sub
  refine ⟨U ∩ W,hu.inter hw,subset_inter ku kw,?_⟩
  intro x hx y hy
  exact (interior_subset (huw (a := (x,y)) ⟨hx.1,hy.2⟩) : (x,y) ∈ S)


theorem uniform_inverse (hK : IsCompact K) (hi : InjOn f K)
    (hr : ∀ x ∈ K, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) ∧ IsUnit (fderiv ℝ f x)) :
    ∃ g : V → V, ∀ x ∈ K, (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      (∀ᶠ z in 𝓝 (f x), ContDiffAt ℝ ∞ g z ∧ f (g z) = z) := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨U,hu,ku,hiu⟩ := injective_open hK hi fun x hx =>
    ⟨(hr x hx).1.self_of_nhds,(hr x hx).2⟩
  let g := Function.invFunOn f U
  have help (y : V) (hy : y ∈ U) (hf : ContDiffAt ℝ ∞ f y) (hi' : IsUnit (fderiv ℝ f y)) :
      ContDiffAt ℝ ∞ g (f y) ∧ (∀ᶠ z in 𝓝 (f y), f (g z) = z) := by
    obtain ⟨b,hb,hl,he⟩ := regular_inverse hf hi'
    have hv : ∀ᶠ z in 𝓝 (f y), b z ∈ U := by
      apply hb.continuousAt.tendsto.eventually
      exact hu.mem_nhds (hl.self_of_nhds.symm ▸ hy)
    have hg : g =ᶠ[𝓝 (f y)] b := by
      filter_upwards [hv,he] with z hz ez
      exact (congrArg g ez.symm).trans (hiu.leftInvOn_invFunOn hz)
    refine ⟨hb.congr_of_eventuallyEq hg,?_⟩
    filter_upwards [hg,he] with z hz ez using by rw [hz,ez]
  refine ⟨g,fun x hx => ?_⟩
  have hu' := hu.mem_nhds (ku hx)
  obtain ⟨hs,hd⟩ := hr x hx
  have hf := hs.self_of_nhds
  obtain ⟨hg,he⟩ := help x (ku hx) hf hd
  refine ⟨Eventually.mono hu' fun _ h => hiu.leftInvOn_invFunOn h,?_⟩
  have hm := hg.continuousAt.tendsto
  rw [show g (f x) = x from hiu.leftInvOn_invFunOn (ku hx)] at hm
  have hd' : ∀ᶠ y in 𝓝 x, IsUnit (fderiv ℝ f y) :=
    (hf.continuousAt_fderiv (by simp)).preimage_mem_nhds (Units.isOpen.mem_nhds hd)
  filter_upwards [he,hm.eventually hs,hm.eventually hd',hm.eventually hu'] with z ez s d u
  exact ⟨ez ▸ (help (g z) u s d).1,ez⟩
end
end HeatKernel.ClassicalGroups.Matching
