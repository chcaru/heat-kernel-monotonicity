/-
Equivariance of the implicit solution for a compact family of symmetries.
-/
import ClassicalGroups.ImplicitTube

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


variable {G : Type} [TopologicalSpace G] [CompactSpace G] {K : Set E}
  {F : ℝ × E × V → V} {a : G → E →L[ℝ] E} {b : G → V →L[ℝ] V}

theorem implicit_symmetric (hk : IsCompact K) (hf : ContDiff ℝ ∞ F) (ha : Continuous a)
    (hb : Continuous b) (hm : ∀ g, MapsTo (a g) K K)
    (he : ∀ g t x y, x ∈ K → F (t,a g x,b g y) = b g (F (t,x,y))) :
    ∃ h : ℝ × E → V,
      (∀ x ∈ K, ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ h z) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, h (t,x) = t • F (t,x,h (t,x)) ∧
        ∀ g, h (t,a g x) = b g (h (t,x))) := by
  obtain ⟨h,H⟩ := implicit_tube hk hf
  refine ⟨h,fun x hx => (H x hx).2.1.mono fun _ hz => hz.1,?_⟩
  let u := fun z : ℝ × G × E => (z.1,z.2.2)
  let w := fun z : ℝ × G × E => (z.1,a z.2.1 z.2.2,b z.2.1 (h (u z)))
  have uniq : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ (univ : Set G) ×ˢ K,
      (w (t,y)).2.2 = t • F (w (t,y)) → h (t,(w (t,y)).2.1) = (w (t,y)).2.2 := by
    apply tube (p := fun z => (w z).2.2 = z.1 • F (w z) →
      h (z.1,(w z).2.1) = (w z).2.2) (isCompact_univ.prod hk)
    rintro ⟨g,x⟩ ⟨_,hx⟩
    have hh : ContinuousAt h (u (0,g,x)) := (H x hx).2.1.self_of_nhds.1.continuousAt
    have hc : ContinuousAt w (0,g,x) :=
      continuousAt_fst.prodMk (((ha.continuousAt.comp continuousAt_snd.fst).clm_apply
        continuousAt_snd.snd).prodMk ((hb.continuousAt.comp continuousAt_snd.fst).clm_apply
        (hh.comp (continuousAt_fst.prodMk continuousAt_snd.snd))))
    have ht := hc.tendsto
    rw [show w (0,g,x) = (0,a g x,0) by simp [w,u,(H x hx).1]] at ht
    exact ht.eventually (H _ (hm g hx)).2.2
  filter_upwards [uniq,tube (p := fun z => h z = z.1 • F (z.1,z.2,h z)) hk
      fun x hx => (H x hx).2.1.mono fun _ hz => hz.2] with t ht hf' x hx
  refine ⟨hf' x hx,fun g => ht (g,x) ⟨mem_univ _,hx⟩ ?_⟩
  change b g (h (t,x)) = t • F (t,a g x,b g (h (t,x)))
  rw [he _ _ _ _ hx,← map_smul]
  exact congrArg (b g) (hf' x hx)
end
end HeatKernel.ClassicalGroups.Matching
